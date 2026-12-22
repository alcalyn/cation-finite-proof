//! The published 14-move cycle must be accepted by every refutation layer.

use cation_proof::embed::{feasible, Encoding, Mode};
use cation_proof::game::{Game, State, Turn, BLACK};
use cation_proof::realize::{turns, Loop};
use cation_proof::{record, refute, schedules};
use schedules::Kind;

fn published() -> Loop {
    let (n, t) = record::parse(include_str!("../records/cycle14-6x6.txt")).unwrap();
    let c = record::replay(n, &t).unwrap().expect("no repetition");
    assert_eq!((n, c.start, c.period), (6, 32, 14));
    assert_eq!(c.entry.to_move, BLACK);
    Loop { n, start: c.entry, turns: t[c.start..c.start + c.period].to_vec() }
}

fn kinds(t: &[Turn]) -> Vec<Kind> {
    t.iter()
        .map(|t| match t {
            Turn::Skip => Kind::S,
            Turn::Place(_, r) => [Kind::Q, Kind::C1, Kind::C2][r.len()],
        })
        .collect()
}

#[test]
fn replays_and_record_round_trips() {
    let text = include_str!("../records/cycle14-6x6.txt").trim();
    let (n, t) = record::parse(text).unwrap();
    assert_eq!(record::write(n, &t), text);
    published().check().unwrap();
}

/// Find the structure and class positions of a cycle among the survivors.
fn locate(lp: &Loop) -> (refute::Structure, Vec<usize>, State) {
    let l = lp.turns.len();
    let sched = schedules::canon(&kinds(&lp.turns));
    assert!(schedules::enumerate(l, 2).contains(&sched), "schedule not enumerated");
    let g = Game::new(lp.n);
    for st in refute::analyze(&sched) {
        // even rotations only: colors stay in place
        let mut s = lp.start.clone();
        for r in 0..l {
            let rot: Vec<Turn> = (0..l).map(|k| lp.turns[(r + k) % l].clone()).collect();
            if r % 2 == 0 && kinds(&rot) == st.sched {
                let mut pos = vec![usize::MAX; st.ncls];
                for (j, t) in rot.iter().enumerate() {
                    if let Turn::Place(p, _) = t {
                        pos[st.cls[j]] = *p;
                    }
                }
                let consistent = turns(&st, &pos) == rot;
                let mut distinct = pos.clone();
                distinct.sort();
                distinct.dedup();
                if consistent && distinct.len() == st.ncls {
                    return (st, pos, s);
                }
            }
            s = g.apply(&s, &lp.turns[r]);
        }
    }
    panic!("structure discarded by the combinatorial layer");
}

#[test]
fn survives_every_layer() {
    let (st, pos, start) = locate(&published());
    assert!(feasible(&st).is_some(), "refuted in the plane");
    let comps = st.components();
    let all: Vec<usize> = (0..comps.len()).collect();
    let mut e = Encoding::new(&st, &comps, &all, Mode::Board(6));
    for (c, &p) in pos.iter().enumerate() {
        e.impose_class(c, p);
    }
    e.impose_board(&start.board);
    assert!(e.solve(), "refuted on its own board");
}

#[test]
fn known_counts() {
    let n: Vec<usize> = [4, 6, 8, 10, 12, 14].iter().map(|&l| schedules::enumerate(l, 2).len()).collect();
    assert_eq!(n, [0, 2, 3, 24, 104, 550]);
    for l in [2, 4, 6, 8, 10] {
        let few = schedules::enumerate(l, 0);
        assert!(few.iter().all(|s| s.iter().filter(|k| **k == Kind::S).count() >= 2));
    }
    let count = |l| schedules::enumerate(l, 2).iter().map(|s| refute::analyze(s).len()).sum::<usize>();
    assert_eq!([count(6), count(8), count(10), count(12)], [0, 0, 29, 598]);
}

/// The key must not depend on the starting turn, symmetry or translation.
#[test]
fn key_is_invariant() {
    let lp = published();
    let mut other = lp.clone();
    other.turns.rotate_left(5);
    let flip = |p: usize| (p % 6) * 6 + 5 - p / 6;
    for t in &mut other.turns {
        if let Turn::Place(p, r) = t {
            *p = flip(*p);
            r.iter_mut().for_each(|x| *x = flip(*x));
            r.sort();
        }
    }
    assert_eq!(lp.key(), other.key());
}
