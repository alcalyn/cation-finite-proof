# Is Cation finite?

**Question.** Cation (Luis Bolaños Mures; the streamlined rules: place a
stone; completing crosscuts forces removal of exactly one enemy stone from
each; completing is banned right after the opponent completed, or in a
crosscut containing the opponent's fresh stone; no passing, but a player with
no legal move is skipped). Prove the game finite or exhibit a cycle.

**Answer: no, Cation is not finite.** A 14-turn cycle is reachable on 6×6, and
14 is the shortest possible period on any board.

| regime | verdict | method |
|---|---|---|
| any board, any period, ≤ 1 skipped turn per period | no cycle (Thm 8) | counting proof |
| any board, period ≤ 12 | **no cycle** | machine refutation (§3) |
| boards up to 4×4, any period | no cycle | exhaustive search (157 737 703 states) |
| 5×5, period 14 | no cycle | §3, and lemma-free SAT check |
| 6×6, period 14 | **exactly one cycle pattern** | §6 |
| 7×7 and 8×8, period 14 | 26 and 175 patterns | §6 |
| period ≥ 16 | not studied | |

Periods are counted in *turns*, skipped turns included, and have nothing to do
with the board size. The 6×6 cycle was not found here: it was announced
separately (found with Claude), and this repository, which had conjectured
finiteness, confirms it.

The cycle, from the empty board (load it at
<https://luigio.github.io/games/Cation.html>, "Load" > "From clipboard"; also in
`records/cycle14-6x6.txt`):

```
6x6 Bb2 We4 Be6 Wf1 Bd1 Wc2 Ba3 Wc4 Ba6 Wf5 Bd4 Wd2 Bf4 Wa4 Ba2 We1 Bb1 Wf2 Ba5 Wf6 Ba1 Wb3 Be2s Wc5 Bc6 Wd6 Bc1 Wd3 Be1 Wb6 Bf3 Wb5 Bc3se We5 Bb4ns Wc2 Bd5ew W- Be3 Wb3ns Bb5 Wd3ew Bb2 Wc5ew B- Wb5 Bc3se We5 Bb4ns Wc2 Bd5ew W- Be3 Wb3ns Bb5 Wd3ew Bb2 Wc5ew B- Wb5 Bc3se We5 Bb4ns Wc2 Bd5ew W- Be3 Wb3ns Bb5 Wd3ew Bb2 Wc5ew B- Wb5
```

State = (board, side to move, last placement, did-last-move-capture). The
swap/pie rule is irrelevant to finiteness (a swap is a color relabeling).
"Cycle" = a reachable repetition of the full state; infinite play exists iff
a reachable cycle exists (finite state space).

## 1. Structure of the rules

**Invariant 1 (crosscut-free).** The board never contains a crosscut: one can
only arise by being completed by a placement, and the mover immediately
removes one of its stones. Hence every crosscut completed by a placement at p
lies in one of the ≤ 4 2×2 squares at p, holding p's diagonal partner of the
mover's color and two enemy stones on p's orthogonal neighbors in the square.

**Lemma 2 (at most 2 removals per move).** The removal set S contains exactly
one of the two enemy stones of each completed crosscut, and S lies inside the
completed crosscuts. Each crosscut's enemy pair is one vertical + one
horizontal neighbor of p. If |S| ≥ 3 it contains both vertical neighbors or
both horizontal ones together with a third stone whose pair is then met
twice. Checking the ≤ 4 squares: |S| ∈ {1, 2} always — a single crosscut
gives exactly 1; three or four simultaneous crosscuts admit only {N,S} or
{E,W}. (User-confirmed reading of the rules.)

**Hotness.** Empty e is *hot for color C* if a C stone at e would complete a
crosscut. Quiet moves ⟺ placements at non-hot points, always legal. Captures
⟺ placements at hot points, legal unless banned. **Skip ⟺ every empty point
of the board is hot for the mover and banned.**

**Lemma 3 (full board = game over).** A full board is crosscut-free, and by
the classical rook/king duality on 2-colored grids, either White connects
left–right orthogonally or Black connects top–bottom by king moves; a
diagonal king step's 2×2 has its two off-diagonal points not both white (no
crosscut), so on a full board one is black — the king chain upgrades to an
orthogonal chain. A winner exists, so the game had already ended.

**Lemma 4 (skips are isolated; s ≤ m).** After M skips, no ban is active
against the opponent (M's latest turn placed nothing, captured nothing), so
*every* empty point is legal for them; an empty point exists (else the game
had ended by Lemma 3), so they place. Symmetrically the turn before a skip
was an opponent placement. Skips are sandwiched between opponent placements;
mapping each skip to the following placement is injective: s ≤ m per period.

**Lemma 5 (protection).** A stone placed at turn t cannot be removed at turn
t+1 (the ko ban protects exactly the opponent's latest-turn stone; removal
requires completing a crosscut containing it). From turn t+3 on it is fair
game — and note that *skipping forfeits protection*: after your skip, your
"latest turn" placed nothing, so no stone of yours is protected.

**Lemma 6 (hot ko shadow).** If a stone at x is captured at turn t via
crosscut {p, d, x, y} (p the capture placement, d its diagonal support, y the
victim's co-stone), then p and d survive (capturer's color), and y survives
by exactly-one — so refilling x by the victim re-completes that crosscut:
**x is hot for the victim at t+1**, and since the victim is capture-banned at
t+1, the victim can never place at t+1 on any point captured at t. Moreover a
*quiet* refill of x **by the victim** later requires the natal square to die
first: one of p, d, y must be removed in between — some capture must intervene.
The *capturer* is not concerned: for that color the natal square is not a
crosscut, so a quiet refill as early as t+2 is possible. (The first version of
this proof applied the condition to both players; see §4.)

## 2. The counting theorem

Fix a cycle with period L (even: the side to move must recur): m placements,
s skips (L = m + s), q quiet moves, captures split into c1 (one removal) and
c2 (two removals).

- **placements = removals** (per period, and per color: a color's placements
  equal its stones removed, which only opponent captures do):
  m = c1 + 2c2, and with m = q + c1 + c2 this forces **q = c2**.
- **Ban injection**: every capture's preceding turn is an opponent non-capture
  (quiet or skip), injectively: c1 + c2 = caps ≤ q + s ⇒ **c1 ≤ s**.
- **Parity**: m ≡ c1 (mod 2) and m ≡ s (mod 2) ⇒ **c1 ≡ s (mod 2)**.

**Lemma 7 (c1 = s is impossible).** c1 = s makes the injection a bijection:
every non-capture turn is immediately followed by a capture; captures are
never consecutive (the ban), so turn types alternate strictly and all captures
sit on one parity — all by one player P, caps = L/2 ≥ 1. The opponent never
captures, so P's stones are never removed, so P never places; but captures
are placements. ∎

**Theorem 8 (no cycle with ≤ 1 skip).** s = 0 forces c1 = 0 = s; s = 1
forces (parity) c1 = 1 = s; both die by Lemma 7. **Any cycle has s ≥ 2 and
c1 ≤ s − 2: infinite play requires a player to be completely locked — no
legal move anywhere — at least twice per period, forever.** ∎

**Lemma 9 (q = c2 ≥ 1).** If q = 0, every placement captures; each capture's
predecessor is then a skip (caps ≤ s) and each skip's successor is a capture
(s ≤ caps, Lemma 4), so skips and captures alternate strictly: one player
only captures, the other only skips — the skipper never places while their
stones are captured every period. ∎

**What a lock means.** M is skipped at turn t, the opponent having placed at
t−1 (Lemma 4):
- **Case A** — the opponent's move captured: every empty point of the entire
  board is M-hot (any hot point is banned).
- **Case B** — the opponent's move was quiet, at z: every empty point must
  complete some crosscut *containing z*; z can only be one of that crosscut's
  two enemy stones, orthogonally adjacent to the empty point. **The whole
  board has ≤ 4 empty points, all adjacent to z.**

## 3. Small periods die (any board size)

`schedules.py` enumerates the cyclic turn-type schedules allowed by §2:
L=4: 0, L=6: 2, L=8: 3, L=10: 24, L=12: 104, L=14: 550. (It also confirms
mechanically that nothing with s ≤ 1 survives, matching Theorem 8.)

**L = 6, by hand.** Both schedules force each color's two placements to
refill the two points the opponent captures at its single capture turn; the
timing forces either a removal at distance 1 after placement (Lemma 5) or an
immediate refill of a just-captured point (Lemma 6). Dead. ∎

**L = 8, by hand.** The refill assignment is forced up to two cases; in each,
three active points acquire pairwise orthogonal adjacency (removals adjoin
their capture placement; a Case-B lock forces all empties to adjoin z) — a
triangle in the grid's adjacency graph, which is bipartite. Dead. ∎

**L = 10 to 14, mechanized** (same lemmas, exhaustively applied, `src/`):
1. `refute.rs`: for each schedule, enumerate every *refill structure* —
   which capture removes each placed stone (Lemma 5, capacities exactly 1 or
   2), which placement refills each vacated point (Lemma 6; each point's
   timeline must tile the period). The forced-adjacency graph (removal ↔
   capture placement, Case-B empties ↔ z) must be simple, bipartite, of
   degree ≤ 4.
2. `embed.rs`: one SAT instance decides whether a set of components of that
   graph can form a cluster in the infinite grid. Its variables are the
   positions of the active points and the static background {B, W, E}; its
   clauses are the remaining rules: exactly-one removal sets, ko bans, quiet
   non-completion, skip locks (Case A/B), crosscut-freeness. Conditions that
   look outside the window are dropped.
   A structure is **dead** if its components cannot be split into feasible
   clusters. Components farther than distance 3 never occur in each other's
   conditions, so this covers every arrangement, with any number of components.

**Lemma 10 (edges do not matter).** Surround a board with stones of one color.
A 2×2 square that is partly outside contains two orthogonally adjacent outside
stones, of equal color, so it is never a crosscut. A cycle on a board therefore
extends to a cycle in the plane: dead in the plane means dead on every board. ∎

| period | schedules | surviving schedules | refill structures | feasible |
|---|---|---|---|---|
| 6 | 2 | 0 | 0 | 0 |
| 8 | 3 | 0 | 0 | 0 |
| 10 | 24 | 9 | 29 | **0** |
| 12 | 104 | 54 | 598 | **0** |
| 14 | 550 | 308 | 30 893 | **3** |

**No cycle of period ≤ 12 exists on any board.** Every verdict is listed in
`logs/embed6-12.txt` and `logs/embed14.txt`; none is undecided.

**Validation.**
- The published cycle is a test case (`cargo test`): its schedule, its
  structure, its layout and its board are accepted by every layer.
- `direct.rs` encodes the bare rules on an n×n board, using none of the lemmas
  above. It confirms that no position recurs after 2 to 12
  turns on 3×3, 4×4, 5×5 and 6×6, nor after 14 turns on 3×3, 4×4 and 5×5; at 14 turns on
  6×6 it finds a cycle by itself.
- The Rust and Python engines agree on 100 078 random positions
  (`crosscheck.py engine`); `cation.py` and `search4.c` on 68 212.
- The corrected Python layers and the Rust program find the same structures
  and give the same verdicts on all 29 structures of period 10 and on a random
  sample of 40 of period 12.

## 4. Two gaps in the first version of this proof

The first version, in Python only, claimed "no period ≤ 12" and conjectured
that Cation is finite. Both of its refutation layers were unsound:
- `refute.py` demanded an intervening capture before *any* quiet refill of a
  captured point, whereas Lemma 6 only justifies it for the victim. This wrongly
  discarded structures at periods 10 (23 kept instead of 29), 12 (387 instead of
  598) and 14 (21 119 instead of 30 893), **including that of the 14-move
  cycle**, where Black quietly refills b5 two turns after capturing there.
- `embed.py`, when testing whether a nearby component could rescue another,
  ignored that a Case-B lock around the quiet stone z of the *other* component
  can justify an empty static point.

Both are fixed. `embed12.log`, `embed14.log` and `refute14.log` predate the
corrections and are kept only as history; the current results are in `logs/`.

## 5. Exhaustive small boards

- 3×3: ACYCLIC — 22 987 reachable states (`search_cycles.py`).
- **4×4: ACYCLIC — 157 737 703 reachable states** (`search4.c`, DFS
  back-edge detection over the full reachable graph, skips, locks and all;
  max DFS depth 53). Locked (skip) states are *common* in random play on
  4×4–6×6 — the skip phenomenon is real. It
  produces no cycle on 4×4, but it does on 6×6 (§6).
- Every game on boards up to 4×4 provably terminates.

Historical note: an early engine bug (removals as per-crosscut choice
functions, up to 4 stones per move, violating exactly-one) produced a fake
20-move "cycle" on 4×4. Under the correct rule those captures are illegal,
and the corrected, cross-validated engines find the 4×4 graph acyclic — a
reminder that the exactly-one capture rule is precisely what makes Cation
terminate on 4×4.

## 6. The cycles of period 14

The three feasible structures share a single schedule:

```
Bc2 Wq Bc2 Wq Bc2 Ws Bq Wc2 Bq Wc2 Bq Wc2 Bs Wq
```

that is, up to rotation and color swap, the one of the published cycle: three
double captures by each player, three quiet moves by each, one lock each. Both
halves are the same with colors swapped, and two of the three structures are
each other's image under that symmetry. There are 11 or 12 active points.

`realize.rs` places these structures on real boards with the exact rules (edges,
whole-board locks, nobody connected). Counting patterns up to starting turn,
color swap, grid symmetry and translation, and ignoring static stones:

| board | patterns |
|---|---|
| 5×5 | 0 |
| 6×6 | 1 (the published cycle) |
| 7×7 | 26 |
| 8×8 | 175 |

The patterns of smaller boards reappear on larger ones. The growth comes mostly
from the structure with 12 active points: its three groups of four are not
rigidly tied together. `records/cycles14.txt` holds one complete game for each
of the 175 patterns, from the empty board through the cycle; every one of them
has been replayed with both engines.

Open: longer periods, and whether a small rule change makes the game finite.
Allowing one capture per turn at most, as suggested in the announcement of the
cycle, is promising: Lemma 9 needs a double capture in every period. It is not
a proof yet, because Lemma 4 (no two skips in a row) must be re-established if
points that would need a double capture become illegal.
