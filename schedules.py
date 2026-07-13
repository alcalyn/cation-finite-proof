"""Enumerate cyclic turn-type schedules that a Cation cycle of period L must
follow, applying the proven arithmetic lemmas:

  kinds: q = quiet placement, c1 = capture removing 1, c2 = capture removing 2,
         s = skip.  Black moves on even turn indices, White on odd.
  (A) capture at t  => turn t-1 (cyclically) is q or s   [ban lemma]
  (B) skip at t     => turns t-1 and t+1 are placements  [no double skip]
  (C) global: q_total = c2_total  [empties balance]
  (D) per color: placements_B = c1_W + 2*c2_W and symmetrically
      [periodicity: stones placed = stones removed, removals by opponent]
  (E) s >= 2 [theorem: no cycle with s <= 1]  (we also list s<=1 "schedules"
      if asked, to double-check the theorem mechanically)
  (F) both players place at least once.

Rotation canonicalization: schedules identical up to cyclic rotation by an
even offset (and color swap + odd rotation) are collapsed.
"""

import sys
from itertools import product

KINDS = ('q', 'c1', 'c2', 's')


def valid(sched):
    L = len(sched)
    # (A), (B)
    for t, k in enumerate(sched):
        prev = sched[(t - 1) % L]
        nxt = sched[(t + 1) % L]
        if k in ('c1', 'c2') and prev not in ('q', 's'):
            return False
        if k == 's' and (prev == 's' or nxt == 's'):
            return False
    stats = {'B': {'q': 0, 'c1': 0, 'c2': 0, 's': 0},
             'W': {'q': 0, 'c1': 0, 'c2': 0, 's': 0}}
    for t, k in enumerate(sched):
        stats['B' if t % 2 == 0 else 'W'][k] += 1
    b, w = stats['B'], stats['W']
    # (C)
    if b['q'] + w['q'] != b['c2'] + w['c2']:
        return False
    # (D)
    mB = b['q'] + b['c1'] + b['c2']
    mW = w['q'] + w['c1'] + w['c2']
    if mB != w['c1'] + 2 * w['c2']:
        return False
    if mW != b['c1'] + 2 * b['c2']:
        return False
    # (F)
    if mB == 0 or mW == 0:
        return False
    return True


def canon(sched):
    L = len(sched)
    best = None
    for r in range(0, L, 2):
        rot = sched[r:] + sched[:r]
        if best is None or rot < best:
            best = rot
    for r in range(1, L, 2):  # color swap = odd rotation
        rot = sched[r:] + sched[:r]
        if rot < best:
            best = rot
    return tuple(best)


def enumerate_L(L, require_s2=True):
    """Recursive enumeration with local pruning (equivalent to filtering the
    full 4^L product through valid(); verified for L <= 12)."""
    seen = set()
    out = []
    sched = [None] * L

    def local_ok(t):
        """check pair constraints involving position t (with wraparound only
        when both endpoints are decided)."""
        k = sched[t]
        prev = sched[t - 1] if t > 0 else None
        if prev is not None:
            if k in ('c1', 'c2') and prev not in ('q', 's'):
                return False
            if k == 's' and prev == 's':
                return False
        if t == L - 1:  # wrap checks
            if sched[0] in ('c1', 'c2') and k not in ('q', 's'):
                return False
            if sched[0] == 's' and k == 's':
                return False
        return True

    def rec(t):
        if t == L:
            sl = list(sched)
            s = sum(1 for k in sl if k == 's')
            if require_s2 and s < 2:
                return
            if not valid(sl):
                return
            c = canon(sl)
            if c not in seen:
                seen.add(c)
                out.append(c)
            return
        for k in KINDS:
            sched[t] = k
            if local_ok(t):
                rec(t + 1)
            sched[t] = None

    rec(0)
    return out


if __name__ == '__main__':
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    # sanity: with s <= 1 nothing should survive (Theorem)
    for L in range(2, 11, 2):
        bad = [c for c in enumerate_L(L, require_s2=False)
               if sum(1 for k in c if k == 's') <= 1]
        assert not bad, f"s<=1 schedule survived at L={L}: {bad[0]}"
    print("mechanical check: no s<=1 schedule satisfies the lemmas (L<=10)")
    for L in range(lo, hi + 1, 2):
        scheds = enumerate_L(L)
        print(f"L={L}: {len(scheds)} canonical schedules with s>=2")
        for c in scheds[:12]:
            print("   ", ' '.join(f"{'BW'[i % 2]}{k}" for i, k in enumerate(c)))
        if len(scheds) > 12:
            print(f"    ... and {len(scheds) - 12} more")
