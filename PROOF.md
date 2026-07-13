# Is Cation finite?

**Question.** Cation (Luis Bolaños Mures; the streamlined rules: place a
stone; completing crosscuts forces removal of exactly one enemy stone from
each; completing is banned right after the opponent completed, or in a
crosscut containing the opponent's fresh stone; no passing, but a player with
no legal move is skipped). Prove the game finite or exhibit a cycle.

**Answer.** No cycle was found, and finiteness is *proven* in every regime we
could decide:

| regime | verdict | method |
|---|---|---|
| any board, any period, ≤ 1 skipped turn per period | **no cycle** (Thm 8) | counting proof |
| boards up to 4×4, everything | **no cycle** | exhaustive search (157 737 703 states) |
| any board, period ≤ 12 (with any skips) | **no cycle** | layered machine refutation |
| any board, period ≥ 14 with ≥ 2 skips per period | open (frontier) | combinatorially narrowed |

A cycle, if any exists, must have period ≥ 14, contain at least two turns on
which a player is completely locked (no legal move anywhere on the board),
occur on a board ≥ 5×5, and satisfy all structural constraints of §2–3.
Every layer of evidence points to: **Cation is finite.**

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
*quiet* refill of x later requires the natal square to die first: one of
p, d, y must be removed in between — some capture must intervene.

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

**L = 10, 12, mechanized** (same lemmas, exhaustively applied):
1. `refute.py`: for each schedule, enumerate every *refill structure* —
   which capture removes each placed stone (Lemma 5, capacities exactly 1 or
   2), which placement refills each vacated point (Lemma 6 shadow; quiet
   refills need an intervening capture; each point's timeline must tile the
   period). Then geometry-free kills: the forced-adjacency graph (removal ↔
   capture placement, Case-B empties ↔ z) must be simple, bipartite, max
   degree 4. Verdicts: L=10: 23 structures survive; L=12: 387.
2. `embed.py`: exhaustive spatial check of survivors. All grid embeddings of
   the forced-adjacency components are enumerated; every remaining rule
   constraint — exactly-one removal sets, ko bans, quiet non-completion,
   skip locks (Case A/B), P0 crosscut-freeness — becomes a SAT instance over
   static background stones {B, W, E}. Far-apart components have disjoint
   constraints (feasible ⟺ each feasible standalone); a time-varying
   "wildcard" relaxation over-approximates any rescue by a nearby component,
   and an explicit close-offset pass covers interacting arrangements.
   **L=10: 0 of 23 structures embeddable. L=12: 0 of 387 embeddable, none
   undecided. No cycle of period ≤ 12 exists on any board.**

**Validation of the pipeline.** The two engines (`cation.py`, `search4.c`)
agree exactly on 68 212 random reachable states. With the parity kills of
step 1 disabled, the spatial layer independently re-refutes all L=8
structures (rediscovering the bipartite obstruction geometrically). The
refutation layers only ever apply *necessary* conditions, and all
relaxations (unconstrained far background, wildcard) are permissive — sound
for refutation.

## 4. Exhaustive small boards

- 3×3: ACYCLIC — 22 987 reachable states (`search_cycles.py`).
- **4×4: ACYCLIC — 157 737 703 reachable states** (`search4.c`, DFS
  back-edge detection over the full reachable graph, skips, locks and all;
  max DFS depth 53). Locked (skip) states are *common* in random play on
  4×4–6×6 — the skip phenomenon is real, yet produces no cycle.
- Every game on boards up to 4×4 provably terminates.

Historical note: an early engine bug (removals as per-crosscut choice
functions, up to 4 stones per move, violating exactly-one) produced a fake
20-move "cycle" on 4×4. Under the correct rule those captures are illegal,
and the corrected, cross-validated engines find the 4×4 graph acyclic — a
reminder that the exactly-one capture rule is precisely what makes Cation
terminate.

## 5. The frontier

Open: cycles of period ≥ 14 with ≥ 2 skips on boards ≥ 5×5. L=14 is already
combinatorially narrowed (550 schedules → 248 with 21 119 refill structures);
the spatial layer is grinding through them in the background (early
snapshot: no embeddable structure found; a handful of 3-component structures
are honestly reported UNDECIDED because the close-offset pass is implemented
only for component pairs). Every constraint that killed L ≤ 12 — double
captures required every period (q = c2 ≥ 1), recurring total lockdowns,
near-full boards for Case-B locks, ko shadows, bipartite adjacency —
tightens with period length. We conjecture, with strong machine-checked
evidence, that **Cation is finite**.
