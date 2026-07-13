"""Cation game engine.

Rules implemented (as given):
- n x n points, initially empty. Black connects top-bottom, White connects left-right.
- Black moves first; players alternate. A move places a stone on an empty point.
- Crosscut: a 2x2 square holding two diagonally adjacent black stones and two
  diagonally adjacent white stones.
- If a placement completes one or more crosscuts, the mover removes a set S of
  enemy stones such that S contains EXACTLY ONE of the two enemy stones of each
  completed crosscut. (All completed crosscuts lie in the four 2x2 squares
  around the placement and their enemy stones are among its four orthogonal
  neighbors; consequently |S| <= 2 always.)
- A placement that would complete a crosscut is ILLEGAL when (a) the opponent's
  previous move completed a crosscut, or (b) the completed crosscut contains the
  stone the opponent placed on their previous move.
- No passing; a player with no legal move is skipped (last-move flags then clear,
  since the opponent no longer "just placed" anything).
- Win: orthogonal chain of your color touching both of your edges. Winning states
  are terminal.

State = (board: bytes, to_move: int, last_pt: int, last_capt: bool)
  last_pt = -1 when there is no previous placement (game start / after a skip).

The swap option on White's first turn is irrelevant to finiteness (a swap is a
color-symmetric relabeling) and is not modeled.
"""

from itertools import combinations

EMPTY, BLACK, WHITE = 0, 1, 2


class Game:
    def __init__(self, n):
        self.n = n
        self.N = n * n
        # For each point p, the 2x2 squares containing p, described relative to
        # p as (diag, o1, o2): diag = the point diagonal to p in the square,
        # o1/o2 = the two points orthogonal to p in the square.
        self.point_squares = [[] for _ in range(self.N)]
        # All 2x2 squares as (a, b, c, d) = (TL, TR, BL, BR), for invariant checks.
        self.squares = []
        for r in range(n - 1):
            for c in range(n - 1):
                a, b = r * n + c, r * n + c + 1
                cc, d = (r + 1) * n + c, (r + 1) * n + c + 1
                self.squares.append((a, b, cc, d))
                for (p, diag, o1, o2) in ((a, d, b, cc), (d, a, b, cc),
                                          (b, cc, a, d), (cc, b, a, d)):
                    self.point_squares[p].append((diag, o1, o2))

    def initial(self):
        return (bytes(self.N), BLACK, -1, False)

    def moves(self, state):
        """All legal moves as (point, frozenset(removed_points))."""
        board, to_move, last_pt, last_capt = state
        opp = 3 - to_move
        res = []
        for p in range(self.N):
            if board[p] != EMPTY:
                continue
            completed = []       # list of (o1, o2): the two enemy stones per crosscut
            banned = False
            for (diag, o1, o2) in self.point_squares[p]:
                if board[diag] == to_move and board[o1] == opp and board[o2] == opp:
                    completed.append((o1, o2))
                    if last_pt == o1 or last_pt == o2:
                        banned = True
            if not completed:
                res.append((p, frozenset()))
                continue
            if last_capt or banned:
                continue  # completing while banned: placement is illegal
            # removal sets: exactly one of the two enemy stones of EACH
            # completed crosscut; candidates are subsets of the involved
            # enemy stones (<= 4 points, and valid sets have size <= 2)
            univ = sorted({q for pr in completed for q in pr})
            for size in (1, 2):
                for sub in combinations(univ, size):
                    ss = set(sub)
                    if all(len(ss & set(pr)) == 1 for pr in completed):
                        res.append((p, frozenset(sub)))
        return res

    def apply(self, state, move):
        board, to_move, last_pt, last_capt = state
        p, rem = move
        nb = bytearray(board)
        nb[p] = to_move
        for q in rem:
            nb[q] = EMPTY
        return (bytes(nb), 3 - to_move, p, bool(rem))

    def skip(self, state):
        """The player to move has no legal move: turn is skipped, flags clear."""
        board, to_move, last_pt, last_capt = state
        return (board, 3 - to_move, -1, False)

    def wins(self, board, color):
        """Does `color` have an orthogonal chain touching both its edges?"""
        n = self.n
        if color == BLACK:
            frontier = [c for c in range(n) if board[c] == BLACK]
            def at_goal(p): return p >= (n - 1) * n
        else:
            frontier = [r * n for r in range(n) if board[r * n] == WHITE]
            def at_goal(p): return p % n == n - 1
        seen = set(frontier)
        while frontier:
            p = frontier.pop()
            if at_goal(p):
                return True
            r, c = divmod(p, n)
            for q in ((p - n if r > 0 else -1), (p + n if r < n - 1 else -1),
                      (p - 1 if c > 0 else -1), (p + 1 if c < n - 1 else -1)):
                if q >= 0 and q not in seen and board[q] == color:
                    seen.add(q)
                    frontier.append(q)
        return False

    def terminal_winner(self, state):
        """Winner if this state is terminal, else None. Only the player who just
        moved can have completed a connection."""
        board, to_move, last_pt, last_capt = state
        mover = 3 - to_move
        if last_pt >= 0 and self.wins(board, mover):
            return mover
        return None

    def crosscut_free(self, board):
        for (a, b, c, d) in self.squares:
            if (board[a] == board[d] != EMPTY and board[b] == board[c] != EMPTY
                    and board[a] != board[b]):
                return False
        return True

    def render(self, board):
        n = self.n
        sym = {EMPTY: '.', BLACK: 'X', WHITE: 'O'}
        return '\n'.join(' '.join(sym[board[r * n + c]] for c in range(n))
                         for r in range(n))
