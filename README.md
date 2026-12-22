# Is Cation finite?

An investigation of whether the connection game **Cation** (Luis Bolaños
Mures; streamlined rules with crosscut captures and a double ko ban) can go
on forever, or whether every game necessarily ends.

**It can go on forever.** A 14-turn cycle on a 6×6 board, reachable from the
empty board, was announced (found with Claude). This repository confirms it and
proves that no shorter cycle exists. See [PROOF.md](PROOF.md).

- No cycle of period ≤ 12 turns exists, on any board.
- At period 14 there is none on 5×5, exactly one pattern on 6×6 (the published
  one), 26 on 7×7 and 175 on 8×8.
- No cycle of any period exists on boards up to 4×4.

"Period" counts turns, skipped turns included. It is not a board size.

An earlier version of this repository conjectured that Cation is finite. Its
claim about periods ≤ 12 was right but its proof had two gaps, now fixed
(PROOF.md §4).

## Records

Load a line at <https://luigio.github.io/games/Cation.html> with "Load" >
"From clipboard".

- `records/cycle14-6x6.txt`: the published cycle
- `records/cycles14.txt`: one game for each of the 175 patterns of period 14
  found on boards up to 8×8

## Rust program

| file | purpose |
|---|---|
| `src/game.rs`, `src/record.rs` | Rules engine; game records of the site |
| `src/schedules.rs` | Cyclic turn-type schedules allowed by the counting theorems |
| `src/refute.rs` | Refill structures and geometry-free refutation |
| `src/embed.rs` | SAT layer: layouts in the plane (any board) or on a given board |
| `src/realize.rs` | Playable cycles and games leading to them |
| `src/direct.rs` | Independent check: the bare rules as SAT, without any lemma |

```
cargo test --release
cargo build --release
P=target/release/cation-proof
$P verify records/cycle14-6x6.txt         # replay the published cycle
$P embed 6 12                             # no cycle of period <= 12 (2 s)
$P embed 14 14 logs/embed14.txt           # period 14 (15 min on 11 cores; resumes)
$P search 14 5,6,7,8 logs/embed14.txt records/cycles14.txt
$P direct 5 2 12                          # lemma-free check (1 min)
```

All cores are used by default; set `RAYON_NUM_THREADS` to use fewer.

## Python reference and exhaustive search

| file | purpose |
|---|---|
| `cation.py` | Reference engine (rules, legality, wins, skips) |
| `crosscheck.py` | Rust against Python: engines, verdicts, records |
| `selftest.py` | Invariant checks, randomized playouts, repetition detection |
| `search_cycles.py` | Exhaustive reachable-graph DFS (used for 3×3) |
| `search4.c` | Same in C (4×4: ACYCLIC, 157 737 703 states) |
| `succtest.c`, `difftest.py` | Differential test: C against Python move generators |
| `schedules.py`, `refute.py`, `embed.py` | First version of the refutation, corrected (`embed.py` needs `python-sat`) |
| `verify_cycle.py`, `verify_embedding.py` | Replay of cycles found by the Python tools |

```
python3 selftest.py 5 1000 lively
gcc -O2 -o search4 search4.c && ./search4    # about 2 GB of RAM, 15 min
python3 crosscheck.py engine
python3 crosscheck.py records records/cycles14.txt 14
```

`embed12.log`, `embed14.log` and `refute14.log` were produced before the
corrections and are obsolete; current results are in `logs/`.
