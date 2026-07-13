"""Engine self-tests + randomized cycle hunting.

Every playout asserts, after every move:
  - the board is crosscut-free (the key structural invariant),
  - captures never happen on consecutive turns.
Each playout keeps a hash of every visited full state; a repeat = a CYCLE.

Playout policies:
  - 'uniform': uniform random legal move.
  - 'lively': avoid immediately winning moves when possible (cooperative,
    keeps the game going), prefer capture moves, to maximize churn.
"""

import random
import sys
from collections import Counter

from cation import Game, EMPTY, BLACK, WHITE


def playout(g, rng, policy, max_moves=4000):
    """Returns (outcome, n_moves, trace_or_None).
    outcome in {'win', 'cycle', 'maxed', 'frozen'}"""
    state = g.initial()
    seen = {state: 0}
    trace = [state]
    prev_skipped = False
    for i in range(max_moves):
        mv = g.moves(state)
        if not mv:
            if prev_skipped:
                return ('frozen', i, trace)
            prev_skipped = True
            state = g.skip(state)
        else:
            prev_skipped = False
            if policy == 'lively':
                caps = [m for m in mv if m[1]]
                pool = caps if caps and rng.random() < 0.8 else mv
                nonwin = [m for m in pool
                          if not g.wins(g.apply(state, m)[0], state[1])]
                m = rng.choice(nonwin if nonwin else pool)
            else:
                m = rng.choice(mv)
            new = g.apply(state, m)
            # --- invariants ---
            assert g.crosscut_free(new[0]), "crosscut survived a move!"
            if new[3]:
                assert not state[3], "consecutive captures!"
            state = new
        if g.terminal_winner(state) is not None:
            return ('win', i + 1, None)
        if state in seen:
            return ('cycle', i + 1, trace + [state])
        seen[state] = i + 1
        trace.append(state)
    return ('maxed', max_moves, trace)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    games = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    policy = sys.argv[3] if len(sys.argv) > 3 else 'lively'
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 12345
    rng = random.Random(seed)
    g = Game(n)
    stats = Counter()
    lengths = []
    for k in range(games):
        outcome, moves, trace = playout(g, rng, policy)
        stats[outcome] += 1
        lengths.append(moves)
        if outcome in ('cycle', 'frozen', 'maxed'):
            print(f"!!! {outcome} in game {k} after {moves} moves")
            if trace:
                st = trace[-1]
                print(g.render(st[0]))
                print(st[1:])
            if outcome in ('cycle', 'frozen'):
                import pickle
                with open(f'{outcome}_{n}x{n}_{k}.pkl', 'wb') as f:
                    pickle.dump(trace, f)
                print(f"trace saved to {outcome}_{n}x{n}_{k}.pkl")
                return
    print(f"{n}x{n}, {games} games, policy={policy}: {dict(stats)}; "
          f"len min/avg/max = {min(lengths)}/{sum(lengths)/len(lengths):.1f}/{max(lengths)}")


if __name__ == '__main__':
    main()
