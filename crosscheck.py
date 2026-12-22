"""Cross-check of the Rust program against the Python reference.

    python3 crosscheck.py engine                 random positions, all moves
    python3 crosscheck.py embed LOG L [SAMPLE]   spatial verdicts of period L
    python3 crosscheck.py records FILE L         replay every record with cation.py

embed compares structures through their number and the verdicts through the
list of feasible ones (needs python-sat); SAMPLE picks that many at random.
"""

import multiprocessing
import os
import random
import subprocess
import sys

from cation import Game, WHITE

BIN = 'target/release/cation-proof'


def engine():
    rng = random.Random(7)
    for n in (3, 4, 5, 6, 7):
        g = Game(n)
        states = []
        while len(states) < 20000:
            s = g.initial()
            while True:
                states.append(s)
                if g.terminal_winner(s) is not None:
                    break
                mv = g.moves(s)
                # prefer captures and avoid wins, to reach crowded positions
                caps = [m for m in mv if m[1]]
                pool = caps if caps and rng.random() < .7 else mv
                pool = [m for m in pool
                        if not g.wins(g.apply(s, m)[0], s[1])] or pool
                s = g.apply(s, rng.choice(pool)) if pool else g.skip(s)
        text = ''.join(f"{''.join(map(str, b))} {t} {l} {int(c)}\n"
                       for b, t, l, c in states)
        out = subprocess.run([BIN, 'moves', str(n)], input=text, text=True,
                             capture_output=True, check=True).stdout
        lines = out.split('\n')[:-1]
        assert len(lines) == len(states)
        skips = 0
        for s, line in zip(states, lines):
            if g.terminal_winner(s) is not None:
                want = 'won'
            else:
                mv = sorted((p, sorted(r)) for p, r in g.moves(s))
                want = ' '.join(f"{p}:{','.join(map(str, r))}" for p, r in mv)
                skips += not mv
            assert want == line, (s, want, line)
        print(f"{n}x{n}: {len(states)} positions agree ({skips} skips)")


def verdict(x):
    from embed import check_structure
    return check_structure(*x[:4])[0]


def embed(log, L, sample=None):
    import refute
    from schedules import enumerate_L
    rust = [x.split()[3] == 'FEASIBLE' for x in open(log)
            if x.split()[0] == str(L)]
    mine = [x for c in enumerate_L(L) for x in refute.analyze(list(c))]
    assert len(rust) == len(mine), (len(rust), len(mine))
    if sample:
        mine = random.Random(1).sample(mine, sample)
        assert not any(rust), "sampling only makes sense when all are dead"
    # one process per core allowed by taskset; very uneven durations
    verdicts = []
    with multiprocessing.Pool(len(os.sched_getaffinity(0))) as pool:
        for v in pool.imap_unordered(verdict, mine):
            verdicts.append(v)
            print(f"  {len(verdicts)}/{len(mine)} {v}", flush=True)
    assert 'UNDECIDED' not in verdicts
    if not sample:
        assert verdicts.count('EMBEDDABLE') == sum(rust)
    else:
        assert 'EMBEDDABLE' not in verdicts
    print(f"L={L}: {len(mine)} of {len(rust)} structures checked, "
          f"verdicts agree ({verdicts.count('DEAD')} dead)")


def records(path, L):
    done = 0
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        size, *toks = line.split()
        n = int(size.split('x')[0])
        g = Game(n)
        s = g.initial()
        seen = {s: 0}
        first = None
        for i, tok in enumerate(toks, 1):
            assert tok[0] == ('W' if s[1] == WHITE else 'B')
            assert g.terminal_winner(s) is None
            if tok[1] == '-':
                assert not g.moves(s), "skip with legal moves"
                s = g.skip(s)
            else:
                j = 2
                while j < len(tok) and tok[j].isdigit():
                    j += 1
                p = (n - int(tok[2:j])) * n + ord(tok[1]) - 97
                step = {'n': -n, 's': n, 'e': 1, 'w': -1}
                m = (p, frozenset(p + step[d] for d in tok[j:]))
                assert m in g.moves(s), (line, i, tok)
                s = g.apply(s, m)
            if s in seen and first is None:
                first = i - seen[s]
            seen.setdefault(s, i)
        assert first == L, (line, first)
        assert g.terminal_winner(s) is None
        done += 1
    print(f"{done} records replayed, each with a cycle of period {L}")


if __name__ == '__main__':
    cmd, *a = sys.argv[1:]
    if cmd == 'engine':
        engine()
    elif cmd == 'embed':
        embed(a[0], int(a[1]), int(a[2]) if len(a) > 2 else None)
    else:
        records(a[0], int(a[1]))
