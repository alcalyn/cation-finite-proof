//! Reference engine, same rules and conventions as cation.py: Black (1)
//! connects top-bottom, White (2) left-right, both orthogonally.

pub const EMPTY: u8 = 0;
pub const BLACK: u8 = 1;
pub const WHITE: u8 = 2;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct State {
    pub board: Vec<u8>,
    pub to_move: u8,
    pub last: Option<usize>,
    pub last_capt: bool,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Turn {
    Skip,
    Place(usize, Vec<usize>),
}

pub struct Game {
    pub n: usize,
    /// for each point: (diagonal, vertical neighbor, horizontal neighbor)
    squares: Vec<Vec<[usize; 3]>>,
}

impl Game {
    pub fn new(n: usize) -> Self {
        let squares = (0..n * n)
            .map(|p| {
                let (r, c) = ((p / n) as i32, (p % n) as i32);
                [(-1, -1), (-1, 1), (1, -1), (1, 1)]
                    .iter()
                    .filter(|(dr, dc)| {
                        (0..n as i32).contains(&(r + dr)) && (0..n as i32).contains(&(c + dc))
                    })
                    .map(|(dr, dc)| {
                        let ix = |r: i32, c: i32| r as usize * n + c as usize;
                        [ix(r + dr, c + dc), ix(r + dr, c), ix(r, c + dc)]
                    })
                    .collect()
            })
            .collect();
        Game { n, squares }
    }

    pub fn initial(&self) -> State {
        State { board: vec![EMPTY; self.n * self.n], to_move: BLACK, last: None, last_capt: false }
    }

    /// Legal placements; empty means that the player is skipped.
    pub fn moves(&self, s: &State) -> Vec<Turn> {
        let opp = 3 - s.to_move;
        let mut out = vec![];
        for p in 0..s.board.len() {
            if s.board[p] != EMPTY {
                continue;
            }
            let done: Vec<[usize; 2]> = self.squares[p]
                .iter()
                .filter(|q| {
                    s.board[q[0]] == s.to_move && s.board[q[1]] == opp && s.board[q[2]] == opp
                })
                .map(|q| [q[1], q[2]])
                .collect();
            if done.is_empty() {
                out.push(Turn::Place(p, vec![]));
                continue;
            }
            if s.last_capt || done.iter().flatten().any(|&x| s.last == Some(x)) {
                continue;
            }
            let mut univ: Vec<usize> = done.iter().flatten().copied().collect();
            univ.sort();
            univ.dedup();
            for mask in 1u32..1 << univ.len() {
                let has = |x: usize| mask >> univ.iter().position(|&y| y == x).unwrap() & 1;
                if done.iter().all(|pair| has(pair[0]) + has(pair[1]) == 1) {
                    out.push(Turn::Place(p, univ.iter().copied().filter(|&x| has(x) == 1).collect()));
                }
            }
        }
        out
    }

    pub fn apply(&self, s: &State, t: &Turn) -> State {
        let mut n = s.clone();
        n.to_move = 3 - s.to_move;
        match t {
            Turn::Skip => {
                n.last = None;
                n.last_capt = false;
            }
            Turn::Place(p, rem) => {
                n.board[*p] = s.to_move;
                for &q in rem {
                    n.board[q] = EMPTY;
                }
                n.last = Some(*p);
                n.last_capt = !rem.is_empty();
            }
        }
        n
    }

    /// Checked move: legality, skips only when forced, and game not over.
    pub fn play(&self, s: &State, t: &Turn) -> Result<State, String> {
        if self.wins(&s.board, BLACK) || self.wins(&s.board, WHITE) {
            return Err("the game is already won".into());
        }
        let moves = self.moves(s);
        match t {
            Turn::Skip if !moves.is_empty() => {
                return Err(format!("skip, but {} legal moves exist", moves.len()))
            }
            Turn::Place(..) if !moves.contains(t) => return Err(format!("illegal move {t:?}")),
            _ => {}
        }
        Ok(self.apply(s, t))
    }

    pub fn wins(&self, b: &[u8], color: u8) -> bool {
        let n = self.n;
        let along = |i: usize| if color == BLACK { i } else { i * n };
        let mut stack: Vec<usize> = (0..n).map(along).filter(|&p| b[p] == color).collect();
        let mut seen = vec![false; n * n];
        stack.iter().for_each(|&p| seen[p] = true);
        while let Some(p) = stack.pop() {
            let (r, c) = (p / n, p % n);
            if (if color == BLACK { r } else { c }) == n - 1 {
                return true;
            }
            let mut go = |ok: bool, q: usize| {
                if ok && !seen[q] && b[q] == color {
                    seen[q] = true;
                    stack.push(q);
                }
            };
            go(r > 0, p.wrapping_sub(n));
            go(r + 1 < n, p + n);
            go(c > 0, p.wrapping_sub(1));
            go(c + 1 < n, p + 1);
        }
        false
    }

    pub fn render(&self, b: &[u8]) -> String {
        b.chunks(self.n)
            .map(|r| r.iter().map(|&x| [". ", "X ", "O "][x as usize]).collect::<String>())
            .collect::<Vec<_>>()
            .join("\n")
    }
}
