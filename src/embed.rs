//! Spatial layer: can a refill structure be laid out on the grid?
//!
//! Class positions and static background stones are SAT variables. The same
//! encoder has two modes:
//!
//! * **Plane**: a window of the infinite grid, large enough for any
//!   arrangement in which the chosen components form one cluster (components
//!   linked by Chebyshev distance <= 3). Conditions that would look outside
//!   the window are dropped, so UNSAT is a proof for every board.
//! * **Board(n)**: the exact rules on a real n x n board, including board
//!   edges, skips over the whole board and the absence of any win. SAT is a
//!   real cycle.
//!
//! Why plane mode covers boards with edges: surround the board with stones of
//! a single color. No 2x2 square with two adjacent equal outside stones can be
//! a crosscut, so a cycle on a board extends to a cycle in the plane.
//!
//! Why distance 3: every condition attached to a class involves points at
//! distance <= 3 from it, so farther classes never appear in it.

use crate::game::{BLACK, WHITE};
use crate::refute::{player, Structure};
use crate::schedules::Kind;
use batsat::{lbool, BasicSolver, Lit, SolverInterface};

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Plane,
    Board(usize),
}

pub struct Encoding {
    solver: BasicSolver,
    yes: Lit,
    pub side: usize,
    /// pos[class][point]; empty for classes outside the chosen subset
    pos: Vec<Vec<Option<Lit>>>,
    /// value[j][point] = [is black, is white] just before turn j
    value: Vec<Vec<[Lit; 2]>>,
}

const DIAG: [(i32, i32); 4] = [(-1, -1), (-1, 1), (1, -1), (1, 1)];
const ORTH: [(i32, i32); 4] = [(-1, 0), (1, 0), (0, -1), (0, 1)];

fn opp(c: u8) -> u8 {
    3 - c
}

fn distances(adj: &[Vec<usize>], from: usize) -> Vec<usize> {
    let mut d = vec![usize::MAX; adj.len()];
    d[from] = 0;
    let mut queue = vec![from];
    let mut i = 0;
    while i < queue.len() {
        let v = queue[i];
        for &x in &adj[v] {
            if d[x] == usize::MAX {
                d[x] = d[v] + 1;
                queue.push(x);
            }
        }
        i += 1;
    }
    d
}

impl Encoding {
    fn var(&mut self) -> Lit {
        Lit::new(self.solver.new_var_default(), true)
    }

    fn clause(&mut self, lits: &[Lit]) {
        self.solver.add_clause_reuse(&mut lits.to_vec());
    }

    fn at_most_one(&mut self, lits: &[Lit]) {
        if lits.len() <= 5 {
            for i in 0..lits.len() {
                for j in 0..i {
                    self.clause(&[!lits[i], !lits[j]]);
                }
            }
            return;
        }
        let mut before = lits[0];
        for &l in &lits[1..] {
            self.clause(&[!before, !l]);
            let s = self.var();
            self.clause(&[!before, s]);
            self.clause(&[!l, s]);
            before = s;
        }
    }

    fn at(&self, p: usize, d: (i32, i32)) -> Option<usize> {
        let r = (p / self.side) as i32 + d.0;
        let c = (p % self.side) as i32 + d.1;
        let ok = |v: i32| (0..self.side as i32).contains(&v);
        (ok(r) && ok(c)).then(|| r as usize * self.side + c as usize)
    }

    /// The 2x2 squares at p as (diagonal, vertical, horizontal).
    fn squares(&self, p: usize) -> Vec<[usize; 3]> {
        DIAG.iter()
            .filter_map(|&(dr, dc)| {
                Some([self.at(p, (dr, dc))?, self.at(p, (dr, 0))?, self.at(p, (0, dc))?])
            })
            .collect()
    }

    fn is(&self, x: usize, j: usize, color: u8) -> Lit {
        self.value[j][x][color as usize - 1]
    }

    /// A literal implying that `mover` completes square `q` at turn `j`, with
    /// the opponent's stone `z` in it if given.
    fn completing(&mut self, q: [usize; 3], j: usize, mover: u8, z: Option<usize>) -> Lit {
        let a = self.var();
        self.clause(&[!a, self.is(q[0], j, mover)]);
        self.clause(&[!a, self.is(q[1], j, opp(mover))]);
        self.clause(&[!a, self.is(q[2], j, opp(mover))]);
        if let Some(z) = z {
            let mut c = vec![!a];
            c.extend([q[1], q[2]].iter().filter_map(|&o| self.pos[z][o]));
            self.clause(&c);
        }
        a
    }

    /// Encode the components `comps[i]` for i in `chosen`.
    pub fn new(st: &Structure, comps: &[Vec<usize>], chosen: &[usize], mode: Mode) -> Self {
        let l = st.period();
        let adj = st.adjacency();
        let whole = chosen.len() == comps.len();
        // (center class, radius) of each chosen component
        let centers: Vec<(usize, usize)> = chosen
            .iter()
            .map(|&i| {
                comps[i]
                    .iter()
                    .map(|&c| {
                        let d = distances(&adj, c);
                        (c, comps[i].iter().map(|&x| d[x]).max().unwrap())
                    })
                    .min_by_key(|x| x.1)
                    .unwrap()
            })
            .collect();
        let reach = centers[0].1 + centers[1..].iter().map(|c| 3 + 2 * c.1).sum::<usize>();
        let side = match mode {
            Mode::Plane => 2 * (reach + 4) + 1,
            Mode::Board(n) => n,
        };
        let npts = side * side;
        let mut solver = BasicSolver::default();
        let yes = Lit::new(solver.new_var_default(), true);
        let mut e = Encoding { solver, yes, side, pos: vec![vec![]; st.ncls], value: vec![] };
        e.clause(&[yes]);

        // --- class positions ---
        let mid = (side / 2) as i32;
        let dist0 = distances(&adj, centers[0].0);
        for &i in chosen {
            for &c in &comps[i] {
                let mut row = vec![None; npts];
                for (p, slot) in row.iter_mut().enumerate() {
                    let (dr, dc) = ((p / side) as i32 - mid, (p % side) as i32 - mid);
                    let ok = match mode {
                        Mode::Board(_) => true,
                        Mode::Plane if dist0[c] != usize::MAX => {
                            let m = (dr.abs() + dc.abs()) as usize;
                            m <= dist0[c] && (dist0[c] - m) % 2 == 0
                        }
                        Mode::Plane => dr.abs().max(dc.abs()) as usize <= reach,
                    };
                    if ok {
                        *slot = Some(e.var());
                    }
                }
                let lits: Vec<Lit> = row.iter().flatten().copied().collect();
                e.clause(&lits);
                e.at_most_one(&lits);
                e.pos[c] = row;
            }
        }
        if mode == Mode::Plane {
            // symmetry: the first neighbor of the center lies to the east
            let first = adj[centers[0].0][0];
            let east = (mid * side as i32 + mid + 1) as usize;
            let lit = e.pos[first][east].unwrap();
            e.clause(&[lit]);
        }
        for &(a, b) in &st.edges {
            for (a, b) in [(a, b), (b, a)] {
                if e.pos[a].is_empty() {
                    continue;
                }
                for p in 0..npts {
                    if let Some(here) = e.pos[a][p] {
                        let mut c = vec![!here];
                        c.extend(ORTH.iter().filter_map(|&d| e.at(p, d)).filter_map(|q| e.pos[b][q]));
                        e.clause(&c);
                    }
                }
            }
        }

        // --- point values ---
        let mut statics = vec![];
        for _ in 0..npts {
            let v = [e.var(), e.var()];
            e.clause(&[!v[0], !v[1]]);
            statics.push(v);
        }
        e.value = vec![statics.clone(); l];
        for p in 0..npts {
            let here: Vec<(usize, Lit)> = (0..st.ncls)
                .filter_map(|c| Some((c, (*e.pos[c].get(p)?)?)))
                .collect();
            if here.is_empty() {
                continue;
            }
            let lits: Vec<Lit> = here.iter().map(|x| x.1).collect();
            e.at_most_one(&lits);
            for j in 0..l {
                let v = [e.var(), e.var()];
                for k in 0..2 {
                    // static unless a class sits here
                    for (a, b) in [(v[k], statics[p][k]), (statics[p][k], v[k])] {
                        let mut c = lits.clone();
                        c.extend([!a, b]);
                        e.clause(&c);
                    }
                    for &(c, at) in &here {
                        let on = st.occ(c, j) == k as u8 + 1;
                        e.clause(&[!at, if on { v[k] } else { !v[k] }]);
                    }
                }
                e.value[j][p] = v;
            }
        }

        // Static conditions only bind near the cluster when other components
        // exist elsewhere: a point may then belong to one of those.
        let near: Option<Vec<Lit>> = (!whole).then(|| {
            let near: Vec<Lit> = (0..npts).map(|_| e.var()).collect();
            for c in 0..st.ncls {
                for p in 0..e.pos[c].len() {
                    let Some(here) = e.pos[c][p] else { continue };
                    for dr in -2..=2 {
                        for dc in -2..=2 {
                            if let Some(q) = e.at(p, (dr, dc)) {
                                e.clause(&[!here, near[q]]);
                            }
                        }
                    }
                }
            }
            near
        });

        // --- turns ---
        for j in 0..l {
            let mover = player(j);
            let prev = (j + l - 1) % l;
            if st.sched[j] == Kind::S {
                let z = st.case_b(j);
                let z_here = z.is_none_or(|z| !e.pos[z].is_empty());
                for x in 0..npts {
                    let squares = e.squares(x);
                    if mode == Mode::Plane && squares.len() < 4 {
                        continue;
                    }
                    let mut c = vec![e.is(x, j, BLACK), e.is(x, j, WHITE)];
                    if z_here {
                        for q in squares {
                            c.push(e.completing(q, j, mover, z));
                        }
                    }
                    if let Some(near) = &near {
                        c.push(!near[x]);
                    }
                    e.clause(&c);
                }
                continue;
            }
            let removed = st.removed(j);
            let banned = (st.sched[prev] == Kind::Q).then(|| st.cls[prev]);
            for p in 0..e.pos[st.cls[j]].len() {
                let Some(here) = e.pos[st.cls[j]][p] else { continue };
                for q in e.squares(p) {
                    // if the move completes q, then ...
                    let done = vec![
                        !here,
                        !e.is(q[0], j, mover),
                        !e.is(q[1], j, opp(mover)),
                        !e.is(q[2], j, opp(mover)),
                    ];
                    let at = |r: usize, x: usize| e.pos[r][x];
                    // ... at least one of its enemy stones is removed,
                    let mut c = done.clone();
                    for &r in &removed {
                        c.extend([q[1], q[2]].iter().filter_map(|&x| at(r, x)));
                    }
                    let mut all = vec![c];
                    // ... not both,
                    for &r in &removed {
                        for &r2 in &removed {
                            if let (true, Some(a), Some(b)) = (r != r2, at(r, q[1]), at(r2, q[2])) {
                                all.push([&done[..], &[!a, !b]].concat());
                            }
                        }
                    }
                    // ... and it does not contain the opponent's fresh stone.
                    if let Some(z) = banned.filter(|&z| !e.pos[z].is_empty()) {
                        for a in [q[1], q[2]].iter().filter_map(|&x| at(z, x)) {
                            all.push([&done[..], &[!a]].concat());
                        }
                    }
                    for c in all {
                        e.clause(&c);
                    }
                }
                // every removed stone belongs to a completed square
                for &r in &removed {
                    for x in ORTH.iter().filter_map(|&d| e.at(p, d)).collect::<Vec<_>>() {
                        let Some(gone) = e.pos[r][x] else { continue };
                        let mut c = vec![!here, !gone];
                        for q in e.squares(p) {
                            if q[1] == x || q[2] == x {
                                c.push(e.completing(q, j, mover, None));
                            }
                        }
                        e.clause(&c);
                    }
                }
            }
        }

        // --- no crosscut on the board before turn 0 ---
        for a in 0..npts {
            let (Some(b), Some(c), Some(d)) = (e.at(a, (0, 1)), e.at(a, (1, 0)), e.at(a, (1, 1)))
            else {
                continue;
            };
            for k in [BLACK, WHITE] {
                e.clause(&[
                    !e.is(a, 0, k),
                    !e.is(d, 0, k),
                    !e.is(b, 0, opp(k)),
                    !e.is(c, 0, opp(k)),
                ]);
            }
        }
        if let Mode::Board(n) = mode {
            e.forbid_wins(l, n);
        }
        e
    }

    /// Reachability from each player's first edge must not touch the other.
    fn forbid_wins(&mut self, l: usize, n: usize) {
        for j in 0..l {
            for k in [BLACK, WHITE] {
                let reach: Vec<Lit> = (0..n * n).map(|_| self.var()).collect();
                for p in 0..n * n {
                    let depth = if k == BLACK { p / n } else { p % n };
                    let stone = self.is(p, j, k);
                    if depth == 0 {
                        self.clause(&[!stone, reach[p]]);
                    }
                    if depth == n - 1 {
                        self.clause(&[!reach[p]]);
                    }
                    for q in ORTH.iter().filter_map(|&d| self.at(p, d)).collect::<Vec<_>>() {
                        self.clause(&[!reach[q], !stone, reach[p]]);
                    }
                }
            }
        }
    }

    pub fn solve(&mut self) -> bool {
        let r = self.solver.solve_limited(&[]);
        assert!(r == lbool::TRUE || r == lbool::FALSE, "solver gave up");
        r == lbool::TRUE
    }

    fn holds(&self, l: Lit) -> bool {
        self.solver.value_lit(l) == lbool::TRUE
    }

    /// Model: position of each encoded class.
    pub fn positions(&self) -> Vec<Option<usize>> {
        self.pos
            .iter()
            .map(|row| row.iter().position(|v| v.is_some_and(|v| self.holds(v))))
            .collect()
    }

    /// Model: the board just before turn 0.
    pub fn board(&self) -> Vec<u8> {
        self.value[0]
            .iter()
            .map(|v| if self.holds(v[0]) { 1 } else if self.holds(v[1]) { 2 } else { 0 })
            .collect()
    }

    /// Exclude (or, for tests, impose) a placement of the classes.
    pub fn block(&mut self, pos: &[usize]) {
        let c: Vec<Lit> = pos.iter().enumerate().map(|(c, &p)| !self.pos[c][p].unwrap()).collect();
        self.clause(&c);
    }

    pub fn impose_class(&mut self, class: usize, point: usize) {
        let l = self.pos[class][point].unwrap_or(!self.yes);
        self.clause(&[l]);
    }

    pub fn impose_board(&mut self, board: &[u8]) {
        for (p, &v) in board.iter().enumerate() {
            for k in [BLACK, WHITE] {
                let l = self.is(p, 0, k);
                self.clause(&[if v == k { l } else { !l }]);
            }
        }
    }
}

/// Clusters (as component index lists) into which the structure can be split
/// so that each one is feasible in the plane; None means that no arrangement
/// exists on any board.
pub fn feasible(st: &Structure) -> Option<Vec<Vec<usize>>> {
    let comps = st.components();
    let n = comps.len();
    let mut memo: Vec<Option<bool>> = vec![None; 1 << n];
    fn members(mask: usize) -> Vec<usize> {
        (0..usize::BITS as usize).filter(|i| mask >> i & 1 == 1).collect()
    }
    fn rec(
        left: usize,
        memo: &mut Vec<Option<bool>>,
        sat: &dyn Fn(&[usize]) -> bool,
        acc: &mut Vec<Vec<usize>>,
    ) -> bool {
        if left == 0 {
            return true;
        }
        let low = left & left.wrapping_neg();
        let mut masks: Vec<usize> =
            (1..=left).filter(|m| m & !left == 0 && m & low != 0).collect();
        masks.sort_by_key(|m| m.count_ones());
        for m in masks {
            let ok = match memo[m] {
                Some(v) => v,
                None => *memo[m].insert(sat(&members(m))),
            };
            if ok {
                acc.push(members(m));
                if rec(left & !m, memo, sat, acc) {
                    return true;
                }
                acc.pop();
            }
        }
        false
    }
    let sat = |c: &[usize]| Encoding::new(st, &comps, c, Mode::Plane).solve();
    let mut acc = vec![];
    rec((1 << n) - 1, &mut memo, &sat, &mut acc).then_some(acc)
}
