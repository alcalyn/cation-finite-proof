"""Spatial layer: decide whether a surviving refill structure (from refute.py)
embeds into the grid with a consistent static background.

Skeleton known: schedule, rem, succ, point classes, per-class occupancy
timeline. Unknowns: class positions and static background stones. All rule
constraints become NOGOOD / OR-of-conjunctions constraints over background
variables (domain {B,W,E}) and resolved literals.

Constraints enforced (all rule-derived, see PROOF.md):
  - capture turn with known removal set R: squares whose enemy pair meets R
    in != 1 stones must NOT complete (exactly-one rule); every removed stone
    needs >=1 completing square containing it; completed squares must avoid
    the opponent's last-placed stone (ko ban);
  - quiet moves complete nothing;
  - skips: every empty point near the action is hot-for-mover (Case B: via a
    square containing the just-placed z; all empties must adjoin z);
  - P0 crosscut-free.

Decomposition: components of the forced-adjacency graph placed far apart
have disjoint constraint sets, so the far arrangement is feasible iff each
component is feasible standalone. A standalone-infeasible component might
still be "rescued" by a nearby component whose stones change over time; the
WILDCARD relaxation (background vars indexed additionally by time, i.e.
allowed to vary freely between turns) over-approximates every such rescue.
Pipeline per structure:
  1. every component standalone-SAT       -> EMBEDDABLE (far witness);
  2. some component wildcard-UNSAT        -> DEAD (no arrangement exists);
  3. otherwise                            -> exhaustive close-offset pass.
"""

import sys

from schedules import enumerate_L
import refute

B, W, E = 'B', 'W', 'E'


def player(t):
    return B if t % 2 == 0 else W


def opp(c):
    return W if c == B else B


def squares_at(p):
    r, c = p
    return [((r + dr, c + dc), (r + dr, c), (r, c + dc))
            for dr, dc in ((-1, -1), (-1, 1), (1, -1), (1, 1))]


def orth(p):
    r, c = p
    return [(r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)]


DIHEDRAL = [lambda p, a=a, b=b, sw=sw: ((a * p[0], b * p[1]) if not sw
                                        else (a * p[1], b * p[0]))
            for a in (1, -1) for b in (1, -1) for sw in (False, True)]


class Embedder:
    def __init__(self, sched, rem, succ, cls):
        self.L = len(sched)
        self.sched = sched
        self.rem = rem
        self.succ = succ
        self.cls = cls
        self.ncls = max(cls.values()) + 1
        self.placements = sorted(cls)
        self.visits = {c: [] for c in range(self.ncls)}
        for t in self.placements:
            self.visits[cls[t]].append((t, rem[t]))
        # occupancy per (class, state j); state j = position before turn j
        self.occ = {}
        for c, vs in self.visits.items():
            for j in range(self.L):
                val = E
                for (t, u) in vs:
                    if (j - (t + 1)) % self.L <= (u - (t + 1)) % self.L:
                        val = player(t)
                        break
                self.occ[(c, j)] = val
        # forced adjacency edges
        self.edges = set()
        for t in self.placements:
            self.edges.add((min(cls[t], cls[rem[t]]),
                            max(cls[t], cls[rem[t]])))
        for sig, k in enumerate(sched):
            if k == 's' and sched[(sig - 1) % self.L] == 'q':
                zc = cls[(sig - 1) % self.L]
                for c in range(self.ncls):
                    if c != zc and self.occ[(c, sig)] == E:
                        self.edges.add((min(c, zc), max(c, zc)))
        # components (BFS order each, first from class of turn 0)
        adj = {c: set() for c in range(self.ncls)}
        for a, b in self.edges:
            adj[a].add(b)
            adj[b].add(a)
        self.adj = adj
        self.comps = []
        seen = set()
        for v0 in [self.cls[0]] + list(range(self.ncls)):
            if v0 in seen:
                continue
            order = [v0]
            seen.add(v0)
            i = 0
            while i < len(order):
                for x in sorted(adj[order[i]]):
                    if x not in seen:
                        seen.add(x)
                        order.append(x)
                i += 1
            self.comps.append(order)

    # ---------- per-component embeddings ----------
    def comp_embeddings(self, ci, dedupe=True):
        """Embeddings of component ci with its first class at (0,0)."""
        comp = self.comps[ci]
        sols = []

        def rec(oi, pos):
            if oi == len(comp):
                sols.append(dict(pos))
                return
            c = comp[oi]
            placed = [d for d in self.adj[c] if d in pos]
            cands = set(orth(pos[placed[0]]))
            for d in placed[1:]:
                cands &= set(orth(pos[d]))
            for p in sorted(cands):
                if p in pos.values():
                    continue
                pos[c] = p
                rec(oi + 1, pos)
                del pos[c]

        rec(1, {comp[0]: (0, 0)})
        if not dedupe:
            return sols
        out, seenk = [], set()
        for pos in sols:
            key = min(tuple(sorted((c, sym(p)) for c, p in pos.items()))
                      for sym in DIHEDRAL)
            if key not in seenk:
                seenk.add(key)
                out.append(pos)
        return out

    # ---------- constraint construction ----------
    def constraints(self, pos, only_comp=None, relax_foreign_z=False):
        """pos: class -> point for ALL classes (others may be far).
        only_comp: restrict generated constraints to those whose points lie
        in the region of that component (used for standalone checks; the
        component must then be placed near the origin, others >= 500 away).
        relax_foreign_z: drop the static-point conditions of a Case-B skip
        whose z belongs to another component. Needed by the wildcard check: if
        that component is close, z may justify an empty static point here.
        Returns (varpts, cons) or None. cons: (kind, payload, time)."""
        cls_at = {p: c for c, p in pos.items()}
        comp_pts = None
        if only_comp is not None:
            comp_pts = {pos[c] for c in self.comps[only_comp]}

        def near_comp(x):
            return comp_pts is None or \
                min(max(abs(x[0] - p[0]), abs(x[1] - p[1]))
                    for p in comp_pts) <= 4

        def val(x, j):
            if x in cls_at:
                return self.occ[(cls_at[x], j)]
            return None

        cons = []
        varpts = set()

        def mkconj(items, j):
            conds = []
            for x, v in items:
                cv = val(x, j)
                if cv is None:
                    conds.append((x, v))
                elif cv != v:
                    return None
            if not conds:
                return 'TRUE'
            for x, v in conds:
                varpts.add(x)
            return tuple(conds)

        def add_ng(items, j):
            c = mkconj(items, j)
            if c == 'TRUE':
                return False
            if c is not None:
                cons.append(('NG', c, j))
            return True

        def add_or(list_items, j):
            alts = []
            for items in list_items:
                c = mkconj(items, j)
                if c == 'TRUE':
                    return True
                if c is not None:
                    alts.append(c)
            if not alts:
                return False
            cons.append(('OR', alts, j))
            return True

        last_place = {t: pos[self.cls[t]] for t in self.placements}
        L = self.L
        for j in range(L):
            kind = self.sched[j]
            prevj = (j - 1) % L
            prev_kind = self.sched[prevj]
            if kind == 's':
                mover = player(j)
                caseB = prev_kind == 'q'
                z = last_place.get(prevj) if caseB else None
                for c in range(self.ncls):
                    if self.occ[(c, j)] != E:
                        continue
                    x = pos[c]
                    if not near_comp(x):
                        continue
                    sqs = squares_at(x)
                    if caseB:
                        if z not in orth(x):
                            return None
                        sqs = [s for s in sqs if z in s]
                    alts = [[(d, mover), (o1, opp(mover)), (o2, opp(mover))]
                            for (d, o1, o2) in sqs]
                    if not add_or(alts, j):
                        return None
                if relax_foreign_z and caseB and not near_comp(z):
                    continue
                shell = set()
                for c in range(self.ncls):
                    p0 = pos[c]
                    if not near_comp(p0):
                        continue
                    for dr in (-2, -1, 0, 1, 2):
                        for dc in (-2, -1, 0, 1, 2):
                            shell.add((p0[0] + dr, p0[1] + dc))
                for x in sorted(shell):
                    if x in cls_at:
                        continue
                    sqs = squares_at(x)
                    if caseB:
                        sqs = [s for s in sqs if z in s]
                    alts = [[(x, B)], [(x, W)]]
                    for (d, o1, o2) in sqs:
                        alts.append([(x, E), (d, mover),
                                     (o1, opp(mover)), (o2, opp(mover))])
                    if not add_or(alts, j):
                        return None
                continue
            p = pos[self.cls[j]]
            if not near_comp(p):
                continue
            pl = player(j)
            po = opp(pl)
            banpt = last_place[prevj] if prev_kind == 'q' else None
            if kind == 'q':
                for (d, o1, o2) in squares_at(p):
                    if not add_ng([(d, pl), (o1, po), (o2, po)], j):
                        return None
            else:
                R = [pos[self.cls[t]] for t in self.placements
                     if self.rem[t] == j]
                for x in R:
                    if x not in orth(p):
                        return None
                    assert val(x, j) == po
                per_stone = {x: [] for x in R}
                for (d, o1, o2) in squares_at(p):
                    k = sum(1 for x in R if x in (o1, o2))
                    comp_ = [(d, pl), (o1, po), (o2, po)]
                    if k != 1 or (banpt is not None and
                                  banpt in (d, o1, o2, p)):
                        if not add_ng(comp_, j):
                            return None
                    else:
                        for x in R:
                            if x in (o1, o2):
                                per_stone[x].append(comp_)
                for x, alts in per_stone.items():
                    if not add_or(alts, j):
                        return None
        # P0 crosscut-freeness near the action
        shell = set()
        for c in range(self.ncls):
            p0 = pos[c]
            if not near_comp(p0):
                continue
            for dr in (-2, -1, 0, 1, 2):
                for dc in (-2, -1, 0, 1, 2):
                    shell.add((p0[0] + dr, p0[1] + dc))
        for x in sorted(shell):
            r, c_ = x
            sq = (x, (r, c_ + 1), (r + 1, c_), (r + 1, c_ + 1))
            for cc in (B, W):
                if not add_ng([(sq[0], cc), (sq[3], cc),
                               (sq[1], opp(cc)), (sq[2], opp(cc))], 0):
                    return None
        return sorted(varpts), cons

    # ---------- solver ----------
    @staticmethod
    def solve(varpts, cons, wildcard=False):
        """SAT-encode and solve. Returns dict var->{B,W,E} or None.
        wildcard: vars additionally indexed by constraint time (over-
        approximation allowing time-varying background)."""
        if wildcard:
            wcons = []
            for kind, payload, j in cons:
                if kind == 'NG':
                    wcons.append(('NG', tuple(((x, j), v) for x, v in payload), j))
                else:
                    wcons.append(('OR', [tuple(((x, j), v) for x, v in alt)
                                         for alt in payload], j))
            cons = wcons
            vs = set()
            for kind, payload, j in cons:
                if kind == 'NG':
                    vs |= {x for x, v in payload}
                else:
                    for alt in payload:
                        vs |= {x for x, v in alt}
            varpts = sorted(vs)
        # E falsifies every NOGOOD condition (all stone-valued): vars not in
        # any OR can be fixed to E; NOGOODs touching them are dropped.
        or_vars = set()
        for kind, payload, j in cons:
            if kind == 'OR':
                for alt in payload:
                    or_vars |= {x for x, v in alt}
        e_fixed = [x for x in varpts if x not in or_vars]
        kept, seen_c = [], set()
        for kind, payload, j in cons:
            if kind == 'NG':
                assert all(v != E for x, v in payload)
                if any(x not in or_vars for x, v in payload):
                    continue
                key = (kind, frozenset(payload))
            else:
                key = (kind, frozenset(frozenset(a) for a in payload))
            if key in seen_c:
                continue
            seen_c.add(key)
            kept.append((kind, payload, j))
        cons = kept
        varpts = [x for x in varpts if x in or_vars]

        from pysat.solvers import Minisat22
        nxt = [0]
        vid = {}

        def newid():
            nxt[0] += 1
            return nxt[0]

        def bvar(x, c):
            key = (x, c)
            if key not in vid:
                vid[key] = newid()
            return vid[key]

        clauses = []
        for x in varpts:
            clauses.append([-bvar(x, B), -bvar(x, W)])
        for kind, payload, j in cons:
            if kind == 'NG':
                clauses.append([-bvar(x, v) for x, v in payload])
            else:
                alt_ids = []
                for alt in payload:
                    a = newid()
                    alt_ids.append(a)
                    for x, v in alt:
                        if v == E:
                            clauses.append([-a, -bvar(x, B)])
                            clauses.append([-a, -bvar(x, W)])
                        else:
                            clauses.append([-a, bvar(x, v)])
                clauses.append(alt_ids)
        with Minisat22(bootstrap_with=clauses) as m:
            if not m.solve():
                return None
            pos_lits = {l for l in m.get_model() if l > 0}
        full = {}
        for x in varpts:
            if vid.get((x, B)) in pos_lits:
                full[x] = B
            elif vid.get((x, W)) in pos_lits:
                full[x] = W
            else:
                full[x] = E
        for x in e_fixed:
            full[x] = E
        return full


def far_pos(emb, comp_embs, choice):
    """Combine per-component embeddings, component ci offset by (1000*ci,0)."""
    pos = {}
    for ci, embc in enumerate(choice):
        for c, p in embc.items():
            pos[c] = (p[0] + 1000 * ci, p[1])
    return pos


def check_structure(sched, rem, succ, cls, stats=None):
    """Returns ('EMBEDDABLE', witness) / ('DEAD', reason)."""
    emb = Embedder(sched, rem, succ, cls)
    ncomp = len(emb.comps)
    all_embs = [emb.comp_embeddings(ci) for ci in range(ncomp)]
    if any(not e for e in all_embs):
        return ('DEAD', "a component admits no grid embedding")
    per_comp_sat = []      # feasible embedding per component (or None)
    for ci in range(ncomp):
        found = None
        wild = False
        for e in all_embs[ci]:
            # place this comp at origin, others at far dummy spots
            pos = dict(e)
            for cj in range(ncomp):
                if cj == ci:
                    continue
                for c, p in all_embs[cj][0].items():
                    pos[c] = (p[0] + 1000 * (cj + 1), p[1])
            got = emb.constraints(pos, only_comp=ci)
            if got is None:
                continue
            varpts, cons = got
            if Embedder.solve(varpts, cons) is not None:
                found = e
                break
            if not wild:
                rel = emb.constraints(pos, only_comp=ci, relax_foreign_z=True)
                if Embedder.solve(*rel, wildcard=True) is not None:
                    wild = True
        per_comp_sat.append(found)
        if found is None and not wild:
            return ('DEAD', f"component {ci} wildcard-unsatisfiable")
    if all(x is not None for x in per_comp_sat):
        pos = {}
        for ci, e in enumerate(per_comp_sat):
            for c, p in e.items():
                pos[c] = (p[0] + 1000 * ci, p[1])
        got = emb.constraints(pos)
        assert got is not None
        varpts, cons = got
        sol = Embedder.solve(varpts, cons)
        assert sol is not None
        return ('EMBEDDABLE', (pos, sol))
    if ncomp == 1:
        return ('DEAD', "single component: no embedding satisfiable")
    # close-offset pass: some comp static-UNSAT but wildcard-SAT
    if ncomp > 2:
        return ('UNDECIDED', f"{ncomp} components need close pass (unimplemented)")
    e1s = all_embs[0]
    e2s = emb.comp_embeddings(1, dedupe=False)
    pts1all = {p for e in e1s for p in e.values()}
    R = max(max(abs(p[0]), abs(p[1])) for p in pts1all) + \
        max(max(abs(p[0]), abs(p[1])) for e in e2s for p in e.values()) + 4
    for e1 in e1s:
        pts1 = set(e1.values())
        for e2 in e2s:
            for orr in range(-R, R + 1):
                for occ_ in range(-R, R + 1):
                    pos = dict(e1)
                    ok = True
                    mind = 99
                    for c, p in e2.items():
                        q = (p[0] + orr, p[1] + occ_)
                        if q in pos.values():
                            ok = False
                            break
                        pos[c] = q
                    if not ok:
                        continue
                    for c in emb.comps[1]:
                        for c0 in emb.comps[0]:
                            d = max(abs(pos[c][0] - pos[c0][0]),
                                    abs(pos[c][1] - pos[c0][1]))
                            mind = min(mind, d)
                    if mind > 4:
                        continue  # equivalent to far arrangement: already done
                    got = emb.constraints(pos)
                    if got is None:
                        continue
                    varpts, cons = got
                    sol = Embedder.solve(varpts, cons)
                    if sol is not None:
                        return ('EMBEDDABLE', (pos, sol))
    return ('DEAD', "no far or close arrangement satisfiable")


def main():
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    for L in range(lo, hi + 1, 2):
        scheds = enumerate_L(L)
        n_emb = n_str = n_und = 0
        for ci_, c in enumerate(scheds):
            for (sched, rem, succ, cls, edges) in refute.analyze(list(c)):
                n_str += 1
                verdict, info = check_structure(sched, rem, succ, cls)
                tag = ' '.join(f"{'BW'[i % 2]}{k}" for i, k in enumerate(sched))
                if verdict == 'EMBEDDABLE':
                    n_emb += 1
                    print(f"L={L}: EMBEDDABLE (potential cycle!): {tag}")
                    print("   pos:", info[0])
                    print("   background:",
                          {k: v for k, v in info[1].items() if v != E})
                    import pickle
                    with open(f'embeddable_L{L}_{n_emb}.pkl', 'wb') as f:
                        pickle.dump((sched, rem, succ, cls, info[0], info[1]), f)
                elif verdict == 'UNDECIDED':
                    n_und += 1
                    print(f"L={L}: UNDECIDED: {tag} ({info})")
            print(f"  [{ci_ + 1}/{len(scheds)} schedules, {n_str} structures, "
                  f"{n_emb} embeddable, {n_und} undecided]", flush=True)
        print(f"L={L}: {n_str} structures -> {n_emb} embeddable, "
              f"{n_und} undecided")


if __name__ == '__main__':
    main()
