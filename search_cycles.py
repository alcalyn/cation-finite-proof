"""Exhaustive DFS over the reachable state graph of n x n Cation.

Detects a cycle (back-edge to a state on the DFS stack) or certifies the
reachable graph acyclic => every game on that board size is finite.

State encoding for the visited map: single int packing (board, capt, last_pt,
to_move). Colors: 0 = on current DFS stack (gray), 1 = finished (black).
"""

import sys
import time

from cation import Game


def encode(state, N):
    board, to_move, last_pt, last_capt = state
    bint = int.from_bytes(board, 'little')
    return (((bint * 2 + (1 if last_capt else 0)) * (N + 2)
             + (last_pt + 1)) * 2 + (to_move - 1))


def successors(g, state):
    """Successor states; empty for terminal (won) states."""
    if g.terminal_winner(state) is not None:
        return
    mv = g.moves(state)
    if not mv:
        yield g.skip(state)
        return
    for m in mv:
        yield g.apply(state, m)


def dfs_cycle(n, report_every=200000):
    g = Game(n)
    N = g.N
    root = g.initial()
    color = {}          # code -> 0 (gray) or 1 (black)
    stack = [(root, successors(g, root))]
    color[encode(root, N)] = 0
    visited = 0
    t0 = time.time()
    max_depth = 0
    while stack:
        state, it = stack[-1]
        adv = False
        for nxt in it:
            code = encode(nxt, N)
            c = color.get(code)
            if c == 0:
                # back-edge: nxt is on the DFS stack => reachable cycle!
                path = [s for (s, _) in stack] + [nxt]
                return ('CYCLE', path, nxt, visited)
            if c is None:
                color[code] = 0
                stack.append((nxt, successors(g, nxt)))
                visited += 1
                if len(stack) > max_depth:
                    max_depth = len(stack)
                if visited % report_every == 0:
                    print(f"  ... {visited} states, depth {len(stack)}, "
                          f"{time.time()-t0:.0f}s", flush=True)
                adv = True
                break
            # c == 1: already fully explored, no cycle through it
        if not adv:
            color[encode(state, N)] = 1
            stack.pop()
    return ('ACYCLIC', None, None, visited)


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    t0 = time.time()
    verdict, path, entry, visited = dfs_cycle(n)
    dt = time.time() - t0
    print(f"{n}x{n}: {verdict} — {visited + 1} reachable states explored "
          f"in {dt:.1f}s")
    if verdict == 'CYCLE':
        import pickle
        idx = next(i for i, s in enumerate(path) if s == entry)
        cyc = path[idx:]
        print(f"cycle of length {len(cyc) - 1} found; entry at DFS depth {idx}")
        with open(f'dfs_cycle_{n}x{n}.pkl', 'wb') as f:
            pickle.dump(path, f)
        g = Game(n)
        for s in cyc:
            print(g.render(s[0]))
            print(s[1:], '\n')
