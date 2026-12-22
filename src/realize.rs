//! From a structure to a playable cycle: complete boards, canonical form of a
//! cycle, and a game leading to it from the empty board.

use crate::embed::{Encoding, Mode};
use crate::game::{Game, State, Turn, BLACK, EMPTY};
use crate::refute::Structure;
use crate::schedules::Kind;

/// A cycle on an n x n board, starting before turn 0 (Black to move).
#[derive(Clone, Debug)]
pub struct Loop {
    pub n: usize,
    pub start: State,
    pub turns: Vec<Turn>,
}

/// The turns of a structure once its classes have positions.
pub fn turns(st: &Structure, pos: &[usize]) -> Vec<Turn> {
    (0..st.period())
        .map(|j| match st.sched[j] {
            Kind::S => Turn::Skip,
            _ => {
                let mut rem: Vec<usize> = st.removed(j).iter().map(|&c| pos[c]).collect();
                rem.sort();
                Turn::Place(pos[st.cls[j]], rem)
            }
        })
        .collect()
}

impl Loop {
    pub fn new(st: &Structure, n: usize, pos: &[usize], board: Vec<u8>) -> Self {
        let turns = turns(st, pos);
        let (last, last_capt) = flags(turns.last().unwrap());
        Loop { n, start: State { board, to_move: BLACK, last, last_capt }, turns }
    }

    /// Replay two periods with the reference engine; both must close.
    pub fn check(&self) -> Result<(), String> {
        let g = Game::new(self.n);
        let mut s = self.start.clone();
        for period in 0..2 {
            for (j, t) in self.turns.iter().enumerate() {
                s = g.play(&s, t).map_err(|e| format!("period {period}, turn {j}: {e}"))?;
            }
            if s != self.start {
                return Err("the state does not recur".into());
            }
        }
        Ok(())
    }

    /// Identity of the cyclic pattern, ignoring static stones: equal for
    /// cycles that differ by starting turn, player swap, grid symmetry or
    /// translation.
    pub fn key(&self) -> Vec<(i32, i32)> {
        let l = self.turns.len();
        let n = self.n as i32;
        let mut best: Option<Vec<(i32, i32)>> = None;
        for r in 0..l {
            if self.turns[r] == Turn::Skip {
                continue;
            }
            for sym in 0..8 {
                let map = |p: usize| {
                    let (mut a, mut b) = (p as i32 / n, p as i32 % n);
                    if sym & 1 == 1 {
                        a = -a;
                    }
                    if sym & 2 == 2 {
                        b = -b;
                    }
                    if sym & 4 == 4 { (b, a) } else { (a, b) }
                };
                let mut origin = (0, 0);
                let mut out = vec![];
                for k in 0..l {
                    match &self.turns[(r + k) % l] {
                        Turn::Skip => out.push((i32::MAX, 0)),
                        Turn::Place(p, rem) => {
                            let q = map(*p);
                            if k == 0 {
                                origin = q;
                            }
                            let rel = |x: (i32, i32)| (x.0 - origin.0, x.1 - origin.1);
                            out.push(rel(q));
                            let mut rem: Vec<_> = rem.iter().map(|&x| rel(map(x))).collect();
                            rem.sort();
                            out.extend(rem);
                            out.push((i32::MAX, 1));
                        }
                    }
                }
                if best.as_ref().is_none_or(|b| out < *b) {
                    best = Some(out);
                }
            }
        }
        best.unwrap()
    }

    /// A full game from the empty board through one period of the cycle, or
    /// None if the bounded search fails (which proves nothing).
    pub fn game(&self, seed: u64, tries: usize) -> Option<Vec<Turn>> {
        let g = Game::new(self.n);
        let mut rng = Rng(seed | 1);
        // enter right after a quiet move: retracting it leaves the previous
        // flags unconstrained
        let mut s = self.start.clone();
        let mut entries = vec![];
        for (j, t) in self.turns.iter().enumerate() {
            s = g.apply(&s, t);
            if matches!(t, Turn::Place(_, r) if r.is_empty()) {
                entries.push((j + 1, s.clone()));
            }
        }
        for k in 0..tries {
            let (j, entry) = &entries[k % entries.len()];
            if let Some(mut game) = lead_in(&g, entry, &mut rng) {
                let l = self.turns.len();
                game.extend((0..l).map(|i| self.turns[(j + i) % l].clone()));
                return Some(game);
            }
        }
        None
    }
}

fn flags(t: &Turn) -> (Option<usize>, bool) {
    match t {
        Turn::Skip => (None, false),
        Turn::Place(p, r) => (Some(*p), !r.is_empty()),
    }
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 33) as usize % n
    }
}

/// Random retraction to the empty board. Retracting any stone of the player
/// who just moved is a legal quiet move read backwards (the later board has no
/// crosscut); retracting captures puts enemy stones back and corrects the
/// stone balance. The result is checked forwards.
fn lead_in(g: &Game, entry: &State, rng: &mut Rng) -> Option<Vec<Turn>> {
    let mut board = entry.board.clone();
    let mut mover = 3 - entry.to_move; // player whose move is retracted
    let mut back: Vec<Turn> = vec![];
    let retract_quiet = |board: &mut Vec<u8>, p: usize| {
        board[p] = EMPTY;
        Turn::Place(p, vec![])
    };
    back.push(retract_quiet(&mut board, entry.last?));
    mover = 3 - mover;
    let mut captured_after = false; // the move played after this one captured
    let mut fresh: Vec<usize> = vec![]; // stones that this move may not have placed
    for _ in 0..4 * board.len() {
        let count = |c: u8| board.iter().filter(|&&x| x == c).count() as i32;
        if count(1) + count(2) == 0 {
            break;
        }
        // a quiet game before Black's (White's) move has equal counts (one
        // more black stone)
        let surplus = count(mover) - count(3 - mover) - i32::from(mover == BLACK);
        let mut stones: Vec<usize> =
            (0..board.len()).filter(|&p| board[p] == mover && !fresh.contains(&p)).collect();
        if stones.is_empty() {
            return None;
        }
        let mut done = None;
        if surplus > 0 && !captured_after {
            // retract a capture by `mover`
            for i in (1..stones.len()).rev() {
                stones.swap(i, rng.below(i + 1));
            }
            'search: for &p in &stones {
                let mut before = board.clone();
                before[p] = EMPTY;
                let n = g.n;
                let (r, c) = (p / n, p % n);
                let mut around = vec![];
                if r > 0 { around.push(p - n) }
                if r + 1 < n { around.push(p + n) }
                if c > 0 { around.push(p - 1) }
                if c + 1 < n { around.push(p + 1) }
                around.retain(|&q| board[q] == EMPTY);
                for mask in 1u32..1 << around.len() {
                    if mask.count_ones() as i32 > surplus.min(2) {
                        continue;
                    }
                    let rem: Vec<usize> =
                        (0..around.len()).filter(|i| mask >> i & 1 == 1).map(|i| around[i]).collect();
                    let mut b = before.clone();
                    rem.iter().for_each(|&q| b[q] = 3 - mover);
                    let mut rem = rem;
                    rem.sort();
                    let s = State { board: b, to_move: mover, last: None, last_capt: false };
                    let t = Turn::Place(p, rem.clone());
                    if g.moves(&s).contains(&t)
                        && !g.wins(&s.board, 1)
                        && !g.wins(&s.board, 2)
                        && crosscut_free(g.n, &s.board)
                    {
                        done = Some((t, s.board));
                        break 'search;
                    }
                }
            }
        }
        match done {
            Some((t, b)) => {
                let Turn::Place(p, rem) = &t else { unreachable!() };
                // the opponent's previous stone cannot be in the crosscut
                fresh = neighbors8(g.n, *p);
                fresh.extend(rem);
                board = b;
                back.push(t);
                captured_after = true;
            }
            None => {
                let p = stones[rng.below(stones.len())];
                back.push(retract_quiet(&mut board, p));
                captured_after = false;
                fresh.clear();
            }
        }
        mover = 3 - mover;
    }
    if board.iter().any(|&x| x != EMPTY) {
        return None;
    }
    back.reverse();
    let mut s = g.initial();
    for t in &back {
        s = g.play(&s, t).ok()?;
    }
    (s == *entry).then_some(back)
}

fn neighbors8(n: usize, p: usize) -> Vec<usize> {
    (0..n * n)
        .filter(|&q| q != p && (q / n).abs_diff(p / n) <= 1 && (q % n).abs_diff(p % n) <= 1)
        .collect()
}

pub fn crosscut_free(n: usize, b: &[u8]) -> bool {
    (0..n * (n - 1)).filter(|p| p % n + 1 < n).all(|p| {
        let (x, y, z, w) = (b[p], b[p + 1], b[p + n], b[p + n + 1]);
        x == EMPTY || y == EMPTY || x != w || y != z || x == y
    })
}

/// Every placement of the structure on the n x n board, one cycle for each
/// (up to translation and mirror images); stops after `limit`. The flag says
/// whether the enumeration is complete.
pub fn on_board(st: &Structure, n: usize, limit: usize) -> (Vec<Loop>, bool) {
    let comps = st.components();
    let all: Vec<usize> = (0..comps.len()).collect();
    let mut e = Encoding::new(st, &comps, &all, Mode::Board(n));
    let mut out = vec![];
    while e.solve() {
        if out.len() == limit {
            return (out, false);
        }
        let pos: Vec<usize> = e.positions().into_iter().map(Option::unwrap).collect();
        let lp = Loop::new(st, n, &pos, e.board());
        if let Err(msg) = lp.check() {
            panic!("the encoder produced an invalid cycle: {msg}\n{lp:?}\n{st:?}");
        }
        out.push(lp);
        for copy in copies(n, &pos) {
            e.block(&copy);
        }
    }
    (out, true)
}

/// All translations and mirror images of a placement that fit on the board.
fn copies(n: usize, pos: &[usize]) -> Vec<Vec<usize>> {
    let n = n as i32;
    let mut out = vec![];
    for flip in 0..4 {
        for dr in -n..=n {
            for dc in -n..=n {
                let moved: Option<Vec<usize>> = pos
                    .iter()
                    .map(|&p| {
                        let (r, c) = (p as i32 / n, p as i32 % n);
                        let r = if flip & 1 == 1 { n - 1 - r } else { r } + dr;
                        let c = if flip & 2 == 2 { n - 1 - c } else { c } + dc;
                        ((0..n).contains(&r) && (0..n).contains(&c)).then(|| (r * n + c) as usize)
                    })
                    .collect();
                out.extend(moved);
            }
        }
    }
    out.sort();
    out.dedup();
    out
}
