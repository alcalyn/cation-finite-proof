//! Cyclic turn-type schedules allowed by the counting theorems (PROOF.md §2).
//! Even turns belong to one player ("Black"), odd turns to the other.

use std::collections::HashSet;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind {
    /// capture removing one stone
    C1,
    /// capture removing two stones
    C2,
    /// quiet placement
    Q,
    /// skipped turn
    S,
}
use Kind::*;

impl Kind {
    pub fn is_capture(self) -> bool {
        matches!(self, C1 | C2)
    }
    pub fn removals(self) -> usize {
        match self {
            C1 => 1,
            C2 => 2,
            _ => 0,
        }
    }
}

pub fn show(sched: &[Kind]) -> String {
    sched
        .iter()
        .enumerate()
        .map(|(i, k)| {
            let k = match k {
                C1 => "c1",
                C2 => "c2",
                Q => "q",
                S => "s",
            };
            format!("{}{k}", ["B", "W"][i % 2])
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// A capture follows a non-capture; skips are never adjacent.
fn pair_ok(prev: Kind, next: Kind) -> bool {
    !(prev.is_capture() && next.is_capture()) && !(prev == S && next == S)
}

fn balanced(s: &[Kind]) -> bool {
    let mut placed = [0usize; 2];
    let mut removed_by = [0usize; 2];
    for (t, k) in s.iter().enumerate() {
        placed[t % 2] += usize::from(*k != S);
        removed_by[t % 2] += k.removals();
    }
    placed[0] == removed_by[1] && placed[1] == removed_by[0] && placed[0] > 0 && placed[1] > 0
}

/// Smallest rotation. Odd rotations are color swaps.
pub fn canon(s: &[Kind]) -> Vec<Kind> {
    (0..s.len())
        .map(|r| [&s[r..], &s[..r]].concat())
        .min()
        .unwrap()
}

/// All canonical schedules of period `len` with at least `min_skips` skips.
pub fn enumerate(len: usize, min_skips: usize) -> Vec<Vec<Kind>> {
    fn rec(
        s: &mut Vec<Kind>,
        len: usize,
        min_skips: usize,
        seen: &mut HashSet<Vec<Kind>>,
        out: &mut Vec<Vec<Kind>>,
    ) {
        if s.len() == len {
            if pair_ok(s[len - 1], s[0])
                && s.iter().filter(|k| **k == S).count() >= min_skips
                && balanced(s)
            {
                let c = canon(s);
                if seen.insert(c.clone()) {
                    out.push(c);
                }
            }
            return;
        }
        for k in [C1, C2, Q, S] {
            if s.last().is_none_or(|&p| pair_ok(p, k)) {
                s.push(k);
                rec(s, len, min_skips, seen, out);
                s.pop();
            }
        }
    }
    let mut out = vec![];
    rec(&mut vec![], len, min_skips, &mut HashSet::new(), &mut out);
    out.sort();
    out
}
