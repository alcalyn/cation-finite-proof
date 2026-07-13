"""Differential test: C successors() vs Python engine on random reachable states."""
import random
import subprocess

from cation import Game, EMPTY, BLACK, WHITE

g = Game(4)


def pack(state):
    board, to_move, last_pt, last_capt = state
    v = 0
    for p in range(16):
        v |= board[p] << (2 * p)
    v |= (last_pt + 1) << 32
    if last_capt:
        v |= 1 << 37
    if to_move == WHITE:
        v |= 1 << 38
    return v


def py_succ(state):
    if g.terminal_winner(state) is not None:
        return None
    mv = g.moves(state)
    if not mv:
        return {pack(g.skip(state))}
    return {pack(g.apply(state, m)) for m in mv}


rng = random.Random(99)
states = []
for _ in range(4000):
    s = g.initial()
    while True:
        states.append(s)
        if g.terminal_winner(s) is not None:
            break
        mv = g.moves(s)
        s = g.skip(s) if not mv else g.apply(s, rng.choice(mv))

proc = subprocess.run(['./succtest'],
                      input='\n'.join(str(pack(s)) for s in states),
                      capture_output=True, text=True)
lines = proc.stdout.strip().split('\n')
assert len(lines) == len(states), (len(lines), len(states))
bad = 0
nterm = 0
for s, line in zip(states, lines):
    parts = line.split()
    cnt = int(parts[0])
    csucc = None if cnt < 0 else set(map(int, parts[1:]))
    psucc = py_succ(s)
    if psucc is None:
        nterm += 1
    if csucc != psucc:
        bad += 1
        print("MISMATCH on:", g.render(s[0]), s[1:], sep='\n')
        print("py:", psucc, "\nc: ", csucc)
        if bad > 3:
            break
if not bad:
    print(f"OK: {len(states)} states agree exactly ({nterm} terminal)")
