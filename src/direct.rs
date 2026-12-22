//! Lemma-free cross-check: the bare rules on an n x n board as one SAT
//! instance, "is there a position that recurs after `l` turns?". It shares no
//! code with the refutation layers and assumes none of their lemmas; only
//! crosscut-freeness (true of every reachable position) is imposed.

use crate::game::{Game, State, Turn, BLACK};
use batsat::{lbool, BasicSolver, Lit, SolverInterface};

pub fn cycle(n: usize, l: usize) -> Option<(State, Vec<Turn>)> {
    let mut s = BasicSolver::default();
    fn new(s: &mut BasicSolver) -> Lit {
        Lit::new(s.new_var_default(), true)
    }
    fn add(s: &mut BasicSolver, c: &[Lit]) {
        s.add_clause_reuse(&mut c.to_vec());
    }
    let np = n * n;
    let orth = |p: usize| -> Vec<usize> {
        (0..np).filter(|&q| (q / n).abs_diff(p / n) + (q % n).abs_diff(p % n) == 1).collect()
    };
    // squares at p: (diagonal, [the two points adjacent to p])
    let squares = |p: usize| -> Vec<(usize, [usize; 2])> {
        (0..np)
            .filter(|&q| (q / n).abs_diff(p / n) == 1 && (q % n).abs_diff(p % n) == 1)
            .map(|q| (q, [q / n * n + p % n, p / n * n + q % n]))
            .collect()
    };
    let grid = |s: &mut BasicSolver| -> Vec<Vec<Lit>> {
        (0..l).map(|_| (0..np).map(|_| new(s)).collect()).collect()
    };
    let val = [grid(&mut s), grid(&mut s)]; // val[color][turn][point], before the turn
    let put = grid(&mut s);
    let gone = grid(&mut s);
    let skip: Vec<Lit> = (0..l).map(|_| new(&mut s)).collect();
    let capt: Vec<Lit> = (0..l).map(|_| new(&mut s)).collect();

    for j in 0..l {
        let (me, op) = (&val[j % 2], &val[1 - j % 2]);
        let (next, prev) = ((j + 1) % l, (j + l - 1) % l);
        // exactly one action
        let mut acts = put[j].clone();
        acts.push(skip[j]);
        add(&mut s, &acts);
        for a in 0..acts.len() {
            for b in 0..a {
                add(&mut s, &[!acts[a], !acts[b]]);
            }
        }
        let mut c = gone[j].clone();
        c.push(!capt[j]);
        add(&mut s, &c);
        for x in 0..np {
            add(&mut s, &[!gone[j][x], capt[j]]);
            add(&mut s, &[!me[j][x], !op[j][x]]);
            // transition
            add(&mut s, &[!put[j][x], !me[j][x]]);
            add(&mut s, &[!put[j][x], !op[j][x]]);
            add(&mut s, &[!put[j][x], me[next][x]]);
            add(&mut s, &[!gone[j][x], op[j][x]]);
            add(&mut s, &[!gone[j][x], !op[next][x]]);
            add(&mut s, &[!me[j][x], me[next][x]]);
            add(&mut s, &[me[j][x], put[j][x], !me[next][x]]);
            add(&mut s, &[!op[j][x], gone[j][x], op[next][x]]);
            add(&mut s, &[op[j][x], !op[next][x]]);
            add(&mut s, &[!gone[j][x], !skip[j]]);
        }
        for p in 0..np {
            let near = orth(p);
            for x in (0..np).filter(|x| !near.contains(x)) {
                add(&mut s, &[!put[j][p], !gone[j][x]]);
            }
            let mut locked = vec![!skip[j], me[j][p], op[j][p]];
            let mut done = vec![];
            for (d, o) in squares(p) {
                // full <=> placing at p completes this square
                let full = new(&mut s);
                add(&mut s, &[!full, me[j][d]]);
                add(&mut s, &[!full, op[j][o[0]]]);
                add(&mut s, &[!full, op[j][o[1]]]);
                add(&mut s, &[full, !me[j][d], !op[j][o[0]], !op[j][o[1]]]);
                let hit = [!put[j][p], !full];
                add(&mut s, &[&hit[..], &[gone[j][o[0]], gone[j][o[1]]]].concat());
                add(&mut s, &[&hit[..], &[!gone[j][o[0]], !gone[j][o[1]]]].concat());
                for ban in [capt[prev], put[prev][o[0]], put[prev][o[1]]] {
                    add(&mut s, &[&hit[..], &[!ban]].concat());
                }
                let banned = new(&mut s);
                add(&mut s, &[!banned, full]);
                add(&mut s, &[!banned, capt[prev], put[prev][o[0]], put[prev][o[1]]]);
                locked.push(banned);
                done.push((o, full));
            }
            add(&mut s, &locked);
            for x in near {
                let mut c = vec![!put[j][p], !gone[j][x]];
                c.extend(done.iter().filter(|(o, _)| o.contains(&x)).map(|(_, f)| *f));
                add(&mut s, &c);
            }
        }
        // nobody has won
        for color in 0..2 {
            let reach: Vec<Lit> = (0..np).map(|_| new(&mut s)).collect();
            for p in 0..np {
                let depth = if color == 0 { p / n } else { p % n };
                if depth == 0 {
                    add(&mut s, &[!val[color][j][p], reach[p]]);
                }
                if depth == n - 1 {
                    add(&mut s, &[!reach[p]]);
                }
                for q in orth(p) {
                    add(&mut s, &[!reach[q], !val[color][j][p], reach[p]]);
                }
            }
        }
    }
    // no crosscut initially
    for a in (0..np).filter(|a| a % n + 1 < n && a / n + 1 < n) {
        for k in 0..2 {
            let (x, y) = (&val[k][0], &val[1 - k][0]);
            add(&mut s, &[!x[a], !x[a + n + 1], !y[a + 1], !y[a + n]]);
        }
    }
    // Every cycle removes stones; rotate it (and transpose the board, which
    // swaps the players' roles) so that Black captures at turn 0.
    add(&mut s, &[capt[0]]);

    let r = s.solve_limited(&[]);
    assert!(r == lbool::TRUE || r == lbool::FALSE, "solver gave up");
    if r == lbool::FALSE {
        return None;
    }
    let on = |x: Lit| s.value_lit(x) == lbool::TRUE;
    let turns: Vec<Turn> = (0..l)
        .map(|j| match (0..np).find(|&p| on(put[j][p])) {
            Some(p) => Turn::Place(p, (0..np).filter(|&x| on(gone[j][x])).collect()),
            None => Turn::Skip,
        })
        .collect();
    let board = (0..np)
        .map(|p| if on(val[0][0][p]) { 1 } else { 2 * u8::from(on(val[1][0][p])) })
        .collect();
    let (last, last_capt) = match &turns[l - 1] {
        Turn::Skip => (None, false),
        Turn::Place(p, r) => (Some(*p), !r.is_empty()),
    };
    let start = State { board, to_move: BLACK, last, last_capt };
    let g = Game::new(n);
    let mut st = start.clone();
    for t in &turns {
        st = g.play(&st, t).expect("direct encoding disagrees with the engine");
    }
    assert_eq!(st, start);
    Some((start, turns))
}
