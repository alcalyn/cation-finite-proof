"""Convert an embeddable structure (from embed.py) into a concrete board and
replay it through the real engine for two full periods, asserting legality
and exact state recurrence. Only used if embed.py reports a survivor.

For Case-A-only schedules the pattern is placed mid-board with empty
surroundings (far static empties are then irrelevant: no skip requires them
hot — wait: it does. See note below).

NOTE: skips require EVERY empty point of the board to be hot-banned; on a
mostly-empty board that fails, so a raw embedding is NOT directly playable:
the full board must be dressed (decorated hot statics / full board). This
script therefore dresses the board: every empty point outside the pattern
gets a decoration making it permanently hot for both colors, or the check
reports which skips fail. This is the final existence gate for any survivor.
"""

import sys
import pickle

from cation import Game, EMPTY, BLACK, WHITE

CB, CW, CE = 'B', 'W', 'E'


def build_and_check(sched, rem, succ, cls, pos, background, margin=3):
    L = len(sched)
    placements = sorted(cls)
    # class occupancy at state 0
    def occ0(c):
        for t in placements:
            if cls[t] != c:
                continue
            u = rem[t]
            if (0 - (t + 1)) % L <= (u - (t + 1)) % L:
                return BLACK if t % 2 == 0 else WHITE
        return EMPTY

    pts = list(pos.values()) + list(background)
    rmin = min(p[0] for p in pts) - margin
    cmin = min(p[1] for p in pts) - margin
    rmax = max(p[0] for p in pts) + margin
    cmax = max(p[1] for p in pts) + margin
    n = max(rmax - rmin, cmax - cmin) + 1
    g = Game(n)

    def idx(p):
        return (p[0] - rmin) * n + (p[1] - cmin)

    board = bytearray(n * n)
    for c, p in pos.items():
        board[idx(p)] = occ0(c)
    for p, v in background.items():
        board[idx(p)] = {CB: BLACK, CW: WHITE, CE: EMPTY}[v]

    # last-move flags entering turn 0 = what turn L-1 did
    kL = sched[L - 1]
    if kL == 's':
        last_pt, last_capt = -1, False
    else:
        last_pt = idx(pos[cls[L - 1]])
        last_capt = kL in ('c1', 'c2')
    state = (bytes(board), BLACK, last_pt, last_capt)

    states = [state]
    for period in range(2):
        for j in range(L):
            k = sched[j]
            mv = g.moves(state)
            if k == 's':
                if mv:
                    return False, f"turn {j}: skip scheduled but {len(mv)} legal moves exist (e.g. {mv[0]})"
                state = g.skip(state)
            else:
                p = idx(pos[cls[j]])
                R = frozenset(idx(pos[cls[t]]) for t in placements
                              if rem[t] == j)
                want = (p, R if k != 'q' else frozenset())
                if want not in mv:
                    return False, f"turn {j}: move {want} not legal"
                state = g.apply(state, want)
            if g.terminal_winner(state) is not None:
                return False, f"turn {j}: position is terminal (won)"
            states.append(state)
    if states[0] != states[L]:
        return False, "state after one period differs from start"
    if states[L] != states[2 * L]:
        return False, "second period differs"
    return True, f"VERIFIED CYCLE on {n}x{n} board!"


if __name__ == '__main__':
    with open(sys.argv[1], 'rb') as f:
        payload = pickle.load(f)
    ok, msg = build_and_check(*payload)
    print(msg)
