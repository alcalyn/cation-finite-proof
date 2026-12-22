//! Game records of https://luigio.github.io/games/Cation.html:
//! `6x6 Bb2 We4 ... Be2s Bc3se W-`. Row 1 is at the bottom; the trailing
//! letters give the directions of the removed stones.

use crate::game::{Game, State, Turn, BLACK};

const DIRS: [(char, i32, i32); 4] = [('n', -1, 0), ('s', 1, 0), ('e', 0, 1), ('w', 0, -1)];

pub fn parse(text: &str) -> Result<(usize, Vec<Turn>), String> {
    let mut it = text.split_whitespace();
    let size = it.next().ok_or("empty record")?;
    let n: usize = size
        .split_once('x')
        .filter(|(a, b)| a == b)
        .and_then(|(a, _)| a.parse().ok())
        .ok_or("bad board size")?;
    let mut turns = vec![];
    for (i, tok) in it.enumerate() {
        let err = || format!("turn {}: cannot read {tok}", i + 1);
        let rest = tok.strip_prefix(['B', 'W'][i % 2]).ok_or_else(err)?;
        if rest == "-" {
            turns.push(Turn::Skip);
            continue;
        }
        let col = rest.chars().next().filter(char::is_ascii_lowercase).ok_or_else(err)?;
        let digits: String = rest[1..].chars().take_while(char::is_ascii_digit).collect();
        let row: usize = digits.parse().map_err(|_| err())?;
        let (r, c) = (n as i32 - row as i32, col as i32 - 'a' as i32);
        let ix = |r: i32, c: i32| {
            let ok = (0..n as i32).contains(&r) && (0..n as i32).contains(&c);
            ok.then_some(r as usize * n + c as usize)
        };
        let mut rem = vec![];
        for ch in rest[1 + digits.len()..].chars() {
            let (_, dr, dc) = DIRS.iter().find(|d| d.0 == ch).ok_or_else(err)?;
            rem.push(ix(r + dr, c + dc).ok_or_else(err)?);
        }
        rem.sort();
        turns.push(Turn::Place(ix(r, c).ok_or_else(err)?, rem));
    }
    Ok((n, turns))
}

pub fn write(n: usize, turns: &[Turn]) -> String {
    let mut out = format!("{n}x{n}");
    for (i, t) in turns.iter().enumerate() {
        out.push(' ');
        out.push(['B', 'W'][i % 2]);
        match t {
            Turn::Skip => out.push('-'),
            Turn::Place(p, rem) => {
                out.push((b'a' + (p % n) as u8) as char);
                out += &(n - p / n).to_string();
                for (ch, dr, dc) in DIRS {
                    let q = *p as i32 + dr * n as i32 + dc;
                    if rem.iter().any(|&x| x as i32 == q) {
                        out.push(ch);
                    }
                }
            }
        }
    }
    out
}

pub struct Cycle {
    /// turns before the first repeated state
    pub start: usize,
    pub period: usize,
    pub entry: State,
}

/// Replay a record from the empty board, checking every turn, and return the
/// first repetition of a full state.
pub fn replay(n: usize, turns: &[Turn]) -> Result<Option<Cycle>, String> {
    let g = Game::new(n);
    let mut states = vec![g.initial()];
    let mut found = None;
    for (i, t) in turns.iter().enumerate() {
        let s = g.play(&states[i], t).map_err(|e| format!("turn {}: {e}", i + 1))?;
        if found.is_none() {
            if let Some(k) = states.iter().position(|x| *x == s) {
                found = Some(Cycle { start: k, period: i + 1 - k, entry: s.clone() });
            }
        }
        states.push(s);
    }
    debug_assert_eq!(states[0].to_move, BLACK);
    Ok(found)
}
