use cation_proof::{direct, embed, game::{Game, State, Turn}, realize, record, refute, schedules};
use rayon::prelude::*;
use refute::Structure;
use std::collections::{BTreeMap, HashMap};
use std::io::{Read, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const USAGE: &str = "\
usage: cation-proof <command>
  verify FILE|-            replay a game record and look for a cycle
  schedules LO HI          count turn-type schedules
  refute LO HI             count surviving refill structures
  embed LO HI [LOG]        decide every structure in the plane (any board);
                           LOG allows an interrupted run to resume
  direct N LO HI           lemma-free check: does an N x N position recur after
                           LO..HI turns?
  moves N                  legal moves of the positions read on stdin (used by
                           crosscheck.py)
  search L N1,N2,.. LOG OUT [LIMIT]
                           list the cycles of period L on real boards, from
                           the feasible structures of LOG; records go to OUT;
                           LIMIT caps placements per structure (default 5000)";

type Res<T> = Result<T, Box<dyn std::error::Error>>;

/// (schedule index, structure index within the schedule, structure)
fn structures(len: usize) -> Vec<(usize, usize, Structure)> {
    schedules::enumerate(len, 2)
        .par_iter()
        .enumerate()
        .flat_map_iter(|(i, s)| {
            refute::analyze(s).into_iter().enumerate().map(move |(k, x)| (i, k, x))
        })
        .collect()
}

/// Verdicts of a log: (period, schedule, structure) -> feasible.
fn read_log(path: &str) -> Res<HashMap<(usize, usize, usize), bool>> {
    let mut out = HashMap::new();
    if let Ok(text) = std::fs::read_to_string(path) {
        // an interrupted run may leave a partial last line
        for line in text.split_inclusive('\n').filter(|l| l.ends_with('\n') && !l.starts_with('#')) {
            let f: Vec<&str> = line.split_whitespace().collect();
            out.insert((f[0].parse()?, f[1].parse()?, f[2].parse()?), f[3] == "FEASIBLE");
        }
    }
    Ok(out)
}

fn cmd_embed(lo: usize, hi: usize, log: Option<&str>) -> Res<()> {
    let known = log.map_or(Ok(HashMap::new()), read_log)?;
    let mut file = match log {
        Some(p) => {
            let old = std::fs::read_to_string(p).unwrap_or_default();
            if !old.is_empty() && !old.ends_with('\n') {
                let cut = old.rfind('\n').map_or(0, |i| i + 1);
                std::fs::write(p, &old[..cut])?;
            }
            Some(std::fs::OpenOptions::new().create(true).append(true).open(p)?)
        }
        None => None,
    };
    if let Some(f) = file.as_mut().filter(|_| known.is_empty()) {
        writeln!(f, "# period schedule structure verdict [clusters of components]")?;
    }
    let file = Mutex::new(file);
    for len in (lo..=hi).step_by(2) {
        let t = Instant::now();
        let all = structures(len);
        let done = AtomicUsize::new(0);
        let feasible: usize = all
            .par_iter()
            .map(|(i, k, st)| {
                let ok = known.get(&(len, *i, *k)).copied().unwrap_or_else(|| {
                    let v = embed::feasible(st);
                    if let Some(f) = file.lock().unwrap().as_mut() {
                        let v = v.as_ref().map_or("DEAD".into(), |c| format!("FEASIBLE {c:?}"));
                        // one write per line, so that lines are never mixed
                        f.write_all(format!("{len} {i} {k} {v}\n").as_bytes()).expect("log");
                    }
                    v.is_some()
                });
                let d = done.fetch_add(1, Ordering::Relaxed) + 1;
                if d % 1000 == 0 {
                    eprintln!("  {d}/{} ({:.0?})", all.len(), t.elapsed());
                }
                usize::from(ok)
            })
            .sum();
        println!(
            "L={len}: {} structures -> {feasible} feasible, {} dead ({:.1?})",
            all.len(),
            all.len() - feasible,
            t.elapsed()
        );
    }
    Ok(())
}

fn cmd_search(len: usize, boards: &str, log: &str, out: &str, limit: usize) -> Res<()> {
    let known = read_log(log)?;
    let all = structures(len);
    if let Some(x) = all.iter().find(|x| !known.contains_key(&(len, x.0, x.1))) {
        return Err(format!("{log} is incomplete (no verdict for {} {})", x.0, x.1).into());
    }
    let alive: Vec<_> = all.iter().filter(|x| known[&(len, x.0, x.1)]).collect();
    println!("L={len}: {} feasible structures", alive.len());
    for (i, k, st) in &alive {
        println!("  {i}/{k}: {}, active points {:?}", schedules::show(&st.sched), st.components());
    }
    let mut patterns: BTreeMap<Vec<(i32, i32)>, realize::Loop> = BTreeMap::new();
    for n in boards.split(',').map(str::parse::<usize>) {
        let n = n?;
        let t = Instant::now();
        let found: Vec<_> = alive.par_iter().map(|x| realize::on_board(&x.2, n, limit)).collect();
        let used = found.iter().filter(|f| !f.0.is_empty()).count();
        let cut = found.iter().filter(|f| !f.1).count();
        for ((i, k, _), (v, _)) in alive.iter().zip(&found) {
            let mut keys: Vec<_> = v.iter().map(realize::Loop::key).collect();
            keys.sort();
            keys.dedup();
            println!("  {n}x{n}, structure {i}/{k}: {} cycles", keys.len());
        }
        let mut here: BTreeMap<_, _> = BTreeMap::new();
        for lp in found.into_iter().flat_map(|f| f.0) {
            here.entry(lp.key()).or_insert(lp);
        }
        let total = here.len();
        let before = patterns.len();
        for (k, lp) in here {
            patterns.entry(k).or_insert(lp);
        }
        println!(
            "{n}x{n}: {used} structures give {total} distinct cycles, {} new{} ({:.1?})",
            patterns.len() - before,
            if cut > 0 { format!("; INCOMPLETE, {cut} structures hit the limit") } else { String::new() },
            t.elapsed()
        );
    }
    let loops: Vec<_> = patterns.into_values().collect();
    let games: Vec<_> = loops.par_iter().map(|lp| lp.game(0x9E3779B97F4A7C15, 20000)).collect();
    let mut f = std::fs::File::create(out)?;
    let mut reached = 0;
    for (lp, game) in loops.iter().zip(&games) {
        match game {
            Some(g) => {
                let c = record::replay(lp.n, g)?.ok_or("the game does not repeat")?;
                if c.period != len {
                    return Err(format!("unexpected period {}", c.period).into());
                }
                reached += 1;
                writeln!(f, "{}", record::write(lp.n, g))?;
            }
            None => writeln!(
                f,
                "# reachability not established: {} from {:?}",
                record::write(lp.n, &lp.turns),
                lp.start.board
            )?,
        }
    }
    println!("{} distinct cycles, {reached} with a game from the empty board -> {out}", loops.len());
    Ok(())
}

fn cmd_verify(path: &str) -> Res<()> {
    let mut text = String::new();
    match path {
        "-" => std::io::stdin().read_to_string(&mut text)?,
        p => std::fs::File::open(p)?.read_to_string(&mut text)?,
    };
    let (mut cycles, mut lines) = (0, 0);
    for line in text.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
        lines += 1;
        let (n, turns) = record::parse(line)?;
        match record::replay(n, &turns)? {
            Some(c) => {
                cycles += 1;
                let body = &turns[c.start..c.start + c.period];
                println!(
                    "{n}x{n}: all {} turns legal; state after turn {} recurs after turn {}: \
                     cycle of period {}\n{}\n{}",
                    turns.len(),
                    c.start,
                    c.start + c.period,
                    c.period,
                    Game::new(n).render(&c.entry.board),
                    record::write(n, body)
                );
            }
            None => println!("{n}x{n}: all {} turns legal, no repetition", turns.len()),
        }
    }
    println!("{lines} records, {cycles} cycles");
    Ok(())
}

/// Input lines: `board to_move last capt`, with last = -1 for none. Output:
/// `won` or the sorted moves `p:q,r` (the skip is an empty line).
fn cmd_moves(n: usize) -> Res<()> {
    let g = Game::new(n);
    let mut out = String::new();
    for line in std::io::stdin().lines() {
        let line = line?;
        let f: Vec<&str> = line.split(' ').collect();
        let s = State {
            board: f[0].bytes().map(|b| b - b'0').collect(),
            to_move: f[1].parse()?,
            last: f[2].parse().ok(),
            last_capt: f[3] == "1",
        };
        if g.wins(&s.board, 3 - s.to_move) {
            out += "won\n";
            continue;
        }
        let mut moves = g.moves(&s);
        moves.sort();
        let text: Vec<String> = moves
            .iter()
            .map(|t| match t {
                Turn::Skip => String::new(),
                Turn::Place(p, r) => {
                    format!("{p}:{}", r.iter().map(usize::to_string).collect::<Vec<_>>().join(","))
                }
            })
            .collect();
        out += &(text.join(" ") + "\n");
    }
    print!("{out}");
    Ok(())
}

fn main() -> Res<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let a: Vec<&str> = args.iter().map(String::as_str).collect();
    let evens = |lo: &str, hi: &str| -> Res<_> { Ok((lo.parse()?..=hi.parse::<usize>()?).step_by(2)) };
    match a[..] {
        ["verify", f] => cmd_verify(f)?,
        ["schedules", lo, hi] => {
            for l in evens(lo, hi)? {
                println!("L={l}: {} canonical schedules with >= 2 skips", schedules::enumerate(l, 2).len());
            }
        }
        ["refute", lo, hi] => {
            for l in evens(lo, hi)? {
                let v = structures(l);
                let mut alive: Vec<usize> = v.iter().map(|x| x.0).collect();
                alive.dedup();
                println!(
                    "L={l}: {} schedules -> {} survive ({} refill structures)",
                    schedules::enumerate(l, 2).len(),
                    alive.len(),
                    v.len()
                );
            }
        }
        ["direct", n, lo, hi] => {
            let n = n.parse()?;
            for l in evens(lo, hi)? {
                let t = Instant::now();
                match direct::cycle(n, l) {
                    None => println!("{n}x{n}, L={l}: no cycle ({:.1?})", t.elapsed()),
                    Some((s, turns)) => println!(
                        "{n}x{n}, L={l}: CYCLE ({:.1?})\n{}\n{}",
                        t.elapsed(),
                        Game::new(n).render(&s.board),
                        record::write(n, &turns)
                    ),
                }
            }
        }
        ["moves", n] => cmd_moves(n.parse()?)?,
        ["embed", lo, hi] => cmd_embed(lo.parse()?, hi.parse()?, None)?,
        ["embed", lo, hi, log] => cmd_embed(lo.parse()?, hi.parse()?, Some(log))?,
        ["search", l, boards, log, out] => cmd_search(l.parse()?, boards, log, out, 5000)?,
        ["search", l, boards, log, out, limit] => {
            cmd_search(l.parse()?, boards, log, out, limit.parse()?)?
        }
        _ => {
            eprintln!("{USAGE}");
            std::process::exit(2);
        }
    }
    Ok(())
}
