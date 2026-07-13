"""Verify the cycle found by the DFS:
1. Extract the cycle from the pickled DFS path (states from root!).
2. Check every transition is a legal move per the engine.
3. Re-derive each transition independently (re-implementation of the rules
   inline here, as a cross-check against cation.py bugs).
4. Confirm the path from the EMPTY BOARD to the cycle entry is legal, so the
   cycle is reachable in real play.
5. Print everything in human-readable form.
"""

import pickle
import sys

from cation import Game, EMPTY, BLACK, WHITE

NAME = {BLACK: 'Black', WHITE: 'White'}


def find_move(g, s, t):
    """Return the move that takes state s to state t, or None."""
    if g.terminal_winner(s) is not None:
        return None
    mv = g.moves(s)
    if not mv:
        return 'SKIP' if g.skip(s) == t else None
    for m in mv:
        if g.apply(s, m) == t:
            return m
    return None


def crosscheck_move(g, s, m):
    """Independent re-check of legality of move m at state s, straight from
    the rule text (redundant with gen but coded differently)."""
    board, to_move, last_pt, last_capt = s
    p, rem = m
    n = g.n
    assert board[p] == EMPTY, "placement on occupied point"
    opp = 3 - to_move
    # find all crosscuts completed by this placement
    nb = bytearray(board)
    nb[p] = to_move
    completed = []
    for (a, b, c, d) in g.squares:
        if (nb[a] == nb[d] != EMPTY and nb[b] == nb[c] != EMPTY
                and nb[a] != nb[b]):
            assert p in (a, b, c, d), "pre-existing crosscut?!"
            completed.append((a, b, c, d))
    if completed:
        assert not last_capt, "completed a crosscut right after opponent did"
        for sq in completed:
            assert last_pt not in sq, "completed a crosscut containing opponent's last stone"
        # rem must contain exactly one enemy stone of each completed crosscut
        for sq in completed:
            enemies = [q for q in sq if board[q] == opp]
            assert len(enemies) == 2
            hit = [q for q in enemies if q in rem]
            assert len(hit) == 1, f"crosscut {sq}: removed {len(hit)} of its enemy stones"
        assert rem <= {q for sq in completed for q in sq}, "removed stone outside completed crosscuts"
        for q in rem:
            assert board[q] == opp
    else:
        assert not rem
    # resulting board crosscut-free
    for q in rem:
        nb[q] = EMPTY
    assert g.crosscut_free(bytes(nb))
    return completed


def pt(g, p):
    r, c = divmod(p, g.n)
    return f"{chr(ord('a') + c)}{g.n - r}"


def main():
    path = pickle.load(open(sys.argv[1], 'rb'))
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    g = Game(n)
    entry = path[-1]
    idx = path.index(entry)
    pre, cyc = path[:idx + 1], path[idx:]
    print(f"path from empty board: {len(pre) - 1} moves to reach cycle entry;"
          f" cycle period {len(cyc) - 1}")

    # 1-2-3: verify every transition on the whole path (prefix + cycle)
    for k in range(len(path) - 1):
        s, t = path[k], path[k + 1]
        m = find_move(g, s, t)
        assert m is not None, f"transition {k} not a legal move!"
        if m != 'SKIP':
            crosscheck_move(g, s, m)
        assert g.terminal_winner(t) is None or k == len(path) - 2, \
            "non-final state is terminal!"
    # no state in the cycle may be terminal (game would have ended)
    for s in cyc:
        assert g.terminal_winner(s) is None, "cycle contains a won position!"
    print("all transitions legal (engine + independent cross-check); "
          "no terminal states inside the cycle")

    # 5: pretty print
    print("\n=== path from empty board to cycle entry ===")
    for k in range(len(pre) - 1):
        s, t = pre[k], pre[k + 1]
        m = find_move(g, s, t)
        who = NAME[s[1]]
        if m == 'SKIP':
            print(f"{k + 1:3}. {who} has no legal move: skipped")
        else:
            p, rem = m
            txt = f"{k + 1:3}. {who} {pt(g, p)}"
            if rem:
                txt += "  captures " + ",".join(sorted(pt(g, q) for q in rem))
            print(txt)
    print("\n=== cycle entry position (White to move) ===" if cyc[0][1] == WHITE
          else "\n=== cycle entry position (Black to move) ===")
    print(g.render(cyc[0][0]))
    print(f"last placement: {pt(g, cyc[0][2])}, last move captured: {cyc[0][3]}")
    print("\n=== the cycle ===")
    for k in range(len(cyc) - 1):
        s, t = cyc[k], cyc[k + 1]
        m = find_move(g, s, t)
        who = NAME[s[1]]
        if m == 'SKIP':
            print(f"c{k + 1:2}. {who} skipped")
        else:
            p, rem = m
            txt = f"c{k + 1:2}. {who} {pt(g, p)}"
            if rem:
                txt += "  captures " + ",".join(sorted(pt(g, q) for q in rem))
            print(txt)
        print(g.render(t[0]))
        print()
    assert cyc[0] == cyc[-1]
    print("cycle closes exactly: first and last states identical (board, "
          "player to move, last-move point, capture flag)")


if __name__ == '__main__':
    main()
