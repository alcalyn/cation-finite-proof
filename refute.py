"""Combinatorial refutation layer for candidate cycle schedules.

For each schedule from schedules.py (rotated so turn 0 is a capture), we
enumerate all consistent "refill structures" and check each against
geometry-free necessary conditions. If none survives, no cycle with that
schedule exists on ANY board.

A refill structure consists of:
  - rem[t] = capture turn that removes the stone placed at turn t
    (u := rem[t] is an *opponent*-parity capture turn, cyclically after t,
     u != t+1 [Lemma 5: protection]; capacity: c1 turns remove 1 stone,
     c2 turns remove 2);
  - succ[slot] = the next placement event at the same board point after the
    removal (defines point classes as orbits of t -> succ[rem[t]]):
      * succ > rem[t] cyclically (point refilled after it is vacated), and
        no wrap past the placement's own next use (interval consistency);
      * succ != rem[t] + 1 [Lemma 6: hot ko shadow — the vacated point is
        hot for the removed color and every completion is banned at u+1;
        for the other color, u+1 has wrong parity anyway];
      * if the successor placement is QUIET and made by the VICTIM, some
        capture turn must lie strictly between rem[t] and succ [natal-square
        breaker: the vacated point stays hot for the victim until one of the
        three surviving crosscut stones disappears, which requires some
        removal in between]. The capturer may refill quietly at once.

Necessary geometric conditions checked on point classes:
  - removals at capture turn u lie in N(point placed at u): forced
    orthogonal adjacencies (removed class, capturing class);
  - Case-B skip at turn σ (preceded by opponent quiet at z): every point
    class that is EMPTY at σ must be orthogonally adjacent to class(z)
    — and there are at most 4 such (degree bound);
  - a class is never adjacent to itself; the forced adjacency graph must be
    BIPARTITE (grid parity) with maximum degree ≤ 4.

Anything passing all checks is reported as a survivor for deeper analysis.
"""

import sys
from itertools import product

from schedules import enumerate_L


def cyc_between(a, b, L):
    """turns strictly between a and b cyclically (a exclusive, b exclusive)."""
    out = []
    t = (a + 1) % L
    while t != b:
        out.append(t)
        t = (t + 1) % L
    return out


def analyze(sched, verbose=False, geom_checks=True):
    """Returns list of surviving refill structures (empty = schedule dead).
    geom_checks=False skips the self-loop/bipartite/degree kills (used to
    validate the spatial layer, which must rediscover them)."""
    L = len(sched)
    # rotate so turn 0 is a capture
    caps = [t for t, k in enumerate(sched) if k in ('c1', 'c2')]
    r = caps[0]
    sched = tuple(sched[r:] + sched[:r])
    placements = [t for t, k in enumerate(sched) if k != 's']
    cap_turns = [t for t, k in enumerate(sched) if k in ('c1', 'c2')]
    capacity = {t: (1 if sched[t] == 'c1' else 2) for t in cap_turns}

    # --- step 1: rem[] assignments ---
    def rem_options(t):
        opts = []
        for u in cap_turns:
            if u % 2 == t % 2:      # capture by the same player can't remove own stone
                continue
            if (t + 1) % L == u:    # Lemma 5 protection
                continue
            opts.append(u)
        return opts

    survivors = []
    opts = {t: rem_options(t) for t in placements}
    if any(not o for o in opts.values()):
        return []

    def gen_rem(i, rem, used):
        if i == len(placements):
            if all(used[u] == capacity[u] for u in cap_turns):
                yield dict(rem)
            return
        t = placements[i]
        for u in opts[t]:
            if used[u] < capacity[u]:
                used[u] += 1
                rem[t] = u
                yield from gen_rem(i + 1, rem, used)
                used[u] -= 1
                del rem[t]

    for rem in gen_rem(0, {}, {u: 0 for u in cap_turns}):
        # --- step 2: succ[] — successor placement of each vacated point ---
        # slots: one per placement t (its stone removed at rem[t]); the point
        # is refilled by some placement succ(t), each placement being the
        # successor of exactly one slot (points are conserved: m slots, m
        # placements, a bijection).
        slots = placements  # slot identified by the placement whose stone is removed

        def succ_options(t):
            u = rem[t]
            outs = []
            for t2 in placements:
                if t2 == t and False:
                    pass
                # t2 must come after u, before wrapping past... interval:
                # the point is empty on (u, t2); consistency with other uses
                # of the same point is enforced by the bijection + interval
                # disjointness check at the end.
                if (t2 - u) % L == 0:
                    continue
                if (t2 - u) % L == 1:
                    continue  # Lemma 6 shadow (u+1 is also wrong parity for
                              # the other color; for same color it's banned-hot)
                # quiet refill BY THE VICTIM needs a breaker capture strictly
                # between. The capturer (same parity as u) needs none: the
                # natal square only threatens the victim's color.
                if sched[t2] == 'q' and (t2 - u) % 2 == 1:
                    if not any(sched[v] in ('c1', 'c2')
                               for v in cyc_between(u, t2, L)):
                        continue
                # the successor placement must not be… placed while the stone
                # is still there: i.e. t2 not in (t, u]: the stone occupies
                # (t, u); t2 in that closed-open range would collide.
                d_t2, d_u = (t2 - t) % L, (u - t) % L
                if 0 < d_t2 <= d_u:
                    continue
                outs.append(t2)
            return outs

        sopts = {t: succ_options(t) for t in slots}
        if any(not o for o in sopts.values()):
            continue

        def gen_succ(i, succ, taken):
            if i == len(slots):
                yield dict(succ)
                return
            t = slots[i]
            for t2 in sopts[t]:
                if t2 in taken:
                    continue
                taken.add(t2)
                succ[t] = t2
                yield from gen_succ(i + 1, succ, taken)
                taken.remove(t2)
                del succ[t]

        for succ in gen_succ(0, {}, set()):
            # --- step 3: point classes = orbits of t -> succ[t] ---
            cls = {}
            cid = 0
            for t in placements:
                if t in cls:
                    continue
                x = t
                while x not in cls:
                    cls[x] = cid
                    x = succ[x]
                cid += 1
            # interval consistency within a class: stone intervals
            # (t, rem[t]] and empty intervals (rem[t], succ[rem... t]] must
            # tile the circle exactly once. Walk the orbit and sum interval
            # lengths: place t -> stone until rem[t] -> empty until succ ->…
            ok = True
            for start in {min(t for t in placements if cls[t] == c)
                          for c in range(cid)}:
                total = 0
                x = start
                while True:
                    u = rem[x]
                    nxt = succ[x]
                    total += (u - x) % L + (nxt - u) % L
                    x = nxt
                    if x == start:
                        break
                    if total > L:
                        ok = False
                        break
                if total != L:
                    ok = False
                if not ok:
                    break
            if not ok:
                continue

            # --- step 4: forced adjacency graph on classes ---
            edges = set()
            dead = False
            for t in placements:
                u = rem[t]
                a, b = cls[t], cls[u]  # removed point adj capture placement
                if a == b and geom_checks:
                    dead = True
                    break
                edges.add((min(a, b), max(a, b)))
            if dead:
                continue
            # Case-B locks
            for sig, k in enumerate(sched):
                if k != 's':
                    continue
                prev = (sig - 1) % L
                if sched[prev] != 'q':
                    continue  # Case A: no combinatorial constraint
                zc = cls[prev]
                # classes empty at sig: point empty on (rem[x], succ[x]]
                for x in placements:
                    u = rem[x]
                    nxt = succ[x]
                    if (sig - u) % L < (nxt - u) % L or \
                       ((sig - u) % L != 0 and nxt == sig):
                        pass
                    d_sig, d_nxt = (sig - u) % L, (nxt - u) % L
                    if 0 < d_sig < d_nxt or (0 < d_sig and d_nxt == 0):
                        c = cls[x]
                        if c == zc and geom_checks:
                            dead = True
                            break
                        edges.add((min(c, zc), max(c, zc)))
                if dead:
                    break
            if dead:
                continue
            # bipartite + degree check
            adj = {}
            for a, b in edges:
                adj.setdefault(a, set()).add(b)
                adj.setdefault(b, set()).add(a)
            if geom_checks and any(len(v) > 4 for v in adj.values()):
                continue
            color = {}
            ok = True
            for v in adj:
                if v in color:
                    continue
                color[v] = 0
                stack = [v]
                while stack and ok:
                    w = stack.pop()
                    for x in adj[w]:
                        if x not in color:
                            color[x] = color[w] ^ 1
                            stack.append(x)
                        elif color[x] == color[w]:
                            ok = False
                            break
                if not ok:
                    break
            if geom_checks and not ok:
                continue
            survivors.append((sched, rem, succ, cls, sorted(edges)))
            if verbose:
                print("SURVIVOR:", sched)
                print("  rem :", rem)
                print("  succ:", succ)
                print("  cls :", cls)
                print("  adj :", sorted(edges))
    return survivors


def main():
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    grand = 0
    for L in range(lo, hi + 1, 2):
        scheds = enumerate_L(L)
        alive = 0
        total_structs = 0
        for c in scheds:
            surv = analyze(list(c))
            total_structs += len(surv)
            if surv:
                alive += 1
                print(f"L={L}: schedule SURVIVES with {len(surv)} structures: "
                      + ' '.join(f"{'BW'[i % 2]}{k}" for i, k in enumerate(c)))
        print(f"L={L}: {len(scheds)} schedules -> {alive} survive "
              f"({total_structs} refill structures)")
        grand += alive
    if grand == 0:
        print("\nALL candidate schedules refuted: no cycle of these periods "
              "exists on any board.")


if __name__ == '__main__':
    main()
