# Is Cation finite?

An investigation of whether the connection game **Cation** (Luis Bolaños
Mures; streamlined rules with crosscut captures and a double ko ban) can go
on forever, or whether every game necessarily ends.

**Answer and proof: see [PROOF.md](PROOF.md).** Summary: no cycle exists in
any regime we could decide — provably none without recurring skipped turns
(pure counting, any board, any period), none at all on boards up to 4×4
(exhaustive search of all 157.7M reachable states), and none of period ≤ 12
on any board (layered combinatorial + spatial refutation).

## Code

| file | purpose |
|---|---|
| `cation.py` | Reference engine (rules, legality, wins, skips) |
| `selftest.py` | Invariant checks + randomized playouts + repetition detection |
| `search_cycles.py` | Exhaustive reachable-graph DFS (Python; used for 3×3) |
| `search4.c` | Same, in C with packed states (4×4: ACYCLIC, 157,737,703 states) |
| `succtest.c` + `difftest.py` | Differential test: C vs Python move generators |
| `schedules.py` | Enumerates cyclic turn-type schedules allowed by the counting theorems |
| `refute.py` | Refill-structure enumeration + geometry-free kills (protection, ko shadow, parity/bipartiteness) |
| `embed.py` | Spatial layer: grid embeddings + SAT over static backgrounds (needs `python-sat`) |
| `verify_cycle.py` / `verify_embedding.py` | Independent replay verification of any claimed cycle |

Reproduce:

```
python3 selftest.py 5 1000 lively     # invariants + random play
gcc -O2 -o search4 search4.c && ./search4    # 4x4 exhaustive (~2 GB RAM, ~15 min)
python3 refute.py 6 12                # combinatorial refutation
python3 embed.py 10 12                # spatial refutation of survivors
```
