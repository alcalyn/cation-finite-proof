//! Refill structures: which capture removes each placed stone, and which
//! placement refills each vacated point. Only geometry-free necessary
//! conditions are applied, so discarding a structure is valid on any board.

use crate::schedules::Kind;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Structure {
    pub sched: Vec<Kind>,
    /// placement turn -> capture turn removing that stone (usize::MAX on skips)
    pub rem: Vec<usize>,
    /// placement turn -> next placement on the same point
    pub succ: Vec<usize>,
    /// placement turn -> point class
    pub cls: Vec<usize>,
    pub ncls: usize,
    /// class pairs forced to be orthogonally adjacent
    pub edges: Vec<(usize, usize)>,
}

pub const NONE: usize = usize::MAX;
pub const EMPTY: u8 = 0;

/// 1 for the player of even turns, 2 for the player of odd turns.
pub fn player(t: usize) -> u8 {
    1 + (t % 2) as u8
}

impl Structure {
    pub fn period(&self) -> usize {
        self.sched.len()
    }

    /// Content of a class just before turn `j`.
    pub fn occ(&self, c: usize, j: usize) -> u8 {
        let l = self.period();
        for t in 0..l {
            if self.cls[t] == c {
                let since = (j + 2 * l - t - 1) % l;
                if since <= (self.rem[t] + 2 * l - t - 1) % l {
                    return player(t);
                }
            }
        }
        EMPTY
    }

    /// Classes of the stones removed at turn `u`.
    pub fn removed(&self, u: usize) -> Vec<usize> {
        (0..self.period())
            .filter(|&t| self.rem[t] == u)
            .map(|t| self.cls[t])
            .collect()
    }

    /// If turn `j` is a skip following a quiet move (Case B), the class of
    /// that quiet move.
    pub fn case_b(&self, j: usize) -> Option<usize> {
        let prev = (j + self.period() - 1) % self.period();
        (self.sched[j] == Kind::S && self.sched[prev] == Kind::Q).then(|| self.cls[prev])
    }

    pub fn adjacency(&self) -> Vec<Vec<usize>> {
        let mut adj = vec![vec![]; self.ncls];
        for &(a, b) in &self.edges {
            adj[a].push(b);
            adj[b].push(a);
        }
        adj
    }

    /// Connected components of the forced-adjacency graph.
    pub fn components(&self) -> Vec<Vec<usize>> {
        let adj = self.adjacency();
        let mut seen = vec![false; self.ncls];
        let mut out = vec![];
        for v in 0..self.ncls {
            if seen[v] {
                continue;
            }
            seen[v] = true;
            let mut comp = vec![v];
            let mut i = 0;
            while i < comp.len() {
                for &x in &adj[comp[i]] {
                    if !seen[x] {
                        seen[x] = true;
                        comp.push(x);
                    }
                }
                i += 1;
            }
            out.push(comp);
        }
        out
    }
}

/// Can the point vacated at `u` (stone placed at `t`) be refilled at `t2`?
fn refill_ok(s: &[Kind], t: usize, u: usize, t2: usize) -> bool {
    let l = s.len();
    let gap = (t2 + l - u) % l;
    // gap 1: hot ko shadow (Lemma 6)
    if gap <= 1 {
        return false;
    }
    // t2 must not fall while the stone is still there
    let d = (t2 + l - t) % l;
    if d > 0 && d <= (u + l - t) % l {
        return false;
    }
    // A quiet refill by the victim needs a capture in between, to destroy the
    // crosscut the stone died in. The capturer (even gap) is not concerned.
    if s[t2] == Kind::Q && gap % 2 == 1 {
        return (1..gap).any(|k| s[(u + k) % l].is_capture());
    }
    true
}

pub fn analyze(sched: &[Kind]) -> Vec<Structure> {
    let r = sched.iter().position(|k| k.is_capture()).unwrap();
    let s: Vec<Kind> = [&sched[r..], &sched[..r]].concat();
    let l = s.len();
    let placements: Vec<usize> = (0..l).filter(|&t| s[t] != Kind::S).collect();
    let mut cx = Ctx {
        cap: s.iter().map(|k| k.removals()).collect(),
        rem: vec![NONE; l],
        succ: vec![NONE; l],
        taken: vec![false; l],
        out: vec![],
        s,
        placements,
    };
    cx.assign_rem(0);
    cx.out
}

struct Ctx {
    s: Vec<Kind>,
    placements: Vec<usize>,
    cap: Vec<usize>,
    rem: Vec<usize>,
    succ: Vec<usize>,
    taken: Vec<bool>,
    out: Vec<Structure>,
}

impl Ctx {
    fn assign_rem(&mut self, i: usize) {
        // capacities sum to the number of placements, so they end up exact
        let Some(&t) = self.placements.get(i) else {
            return self.assign_succ(0);
        };
        let l = self.s.len();
        // opponent captures only; distance 1 is protected (Lemma 5)
        for u in 0..l {
            if self.cap[u] > 0 && u % 2 != t % 2 && (t + 1) % l != u {
                self.cap[u] -= 1;
                self.rem[t] = u;
                self.assign_rem(i + 1);
                self.rem[t] = NONE;
                self.cap[u] += 1;
            }
        }
    }

    fn assign_succ(&mut self, i: usize) {
        let Some(&t) = self.placements.get(i) else {
            return self.finish();
        };
        for k in 0..self.placements.len() {
            let t2 = self.placements[k];
            if !self.taken[t2] && refill_ok(&self.s, t, self.rem[t], t2) {
                self.taken[t2] = true;
                self.succ[t] = t2;
                self.assign_succ(i + 1);
                self.succ[t] = NONE;
                self.taken[t2] = false;
            }
        }
    }

    fn finish(&mut self) {
        let l = self.s.len();
        let mut cls = vec![NONE; l];
        let mut ncls = 0;
        for &t in &self.placements {
            if cls[t] != NONE {
                continue;
            }
            // the timeline of a point must tile the period exactly once
            let (mut x, mut total) = (t, 0);
            while cls[x] == NONE {
                cls[x] = ncls;
                let (u, n) = (self.rem[x], self.succ[x]);
                total += (u + l - x) % l + (n + l - u) % l;
                x = n;
            }
            if total != l {
                return;
            }
            ncls += 1;
        }
        let mut st = Structure {
            sched: self.s.clone(),
            rem: self.rem.clone(),
            succ: self.succ.clone(),
            cls,
            ncls,
            edges: vec![],
        };
        let mut edges = vec![];
        for &t in &self.placements {
            edges.push((st.cls[t], st.cls[st.rem[t]]));
        }
        for j in 0..l {
            if let Some(z) = st.case_b(j) {
                edges.extend((0..ncls).filter(|&c| st.occ(c, j) == EMPTY).map(|c| (c, z)));
            }
        }
        if edges.iter().any(|(a, b)| a == b) {
            return;
        }
        for e in &mut edges {
            *e = (e.0.min(e.1), e.0.max(e.1));
        }
        edges.sort();
        edges.dedup();
        st.edges = edges;
        if feasible_graph(&st) {
            self.out.push(st);
        }
    }
}

/// Grid subgraph necessary conditions: degree <= 4 and bipartite.
fn feasible_graph(st: &Structure) -> bool {
    let adj = st.adjacency();
    if adj.iter().any(|a| a.len() > 4) {
        return false;
    }
    let mut color = vec![2u8; st.ncls];
    for comp in st.components() {
        color[comp[0]] = 0;
        for &v in &comp {
            for &x in &adj[v] {
                if color[x] == 2 {
                    color[x] = 1 - color[v];
                } else if color[x] == color[v] {
                    return false;
                }
            }
        }
    }
    true
}
