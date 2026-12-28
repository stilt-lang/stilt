//! The `>` that closes each `<` of the tokens, as `::<…>` reads it: found for every `<` in one
//! pass over the tokens, rather than by a scan from each, which a chain of `::<` would make cost
//! the square of its length.

use crate::SyntaxKind::*;
use crate::foreign::Cx;

/// The `>` that closes each `<` that one closes, by the index of the `<`.
pub(super) struct Closings(Vec<(usize, usize)>);

impl Closings {
    /// The `>` that closes the `<` at token `open`, if one does.
    pub(super) fn of(&self, open: usize) -> Option<usize> {
        let found = self.0.binary_search_by_key(&open, |&(angle, _)| angle);
        found.ok().map(|k| self.0[k].1)
    }
}

/// The `>` that closes each `<` of the tokens: going on from the `<`, the token at which as many
/// `<` are closed as are opened, counting a `>>` as two `>` where at least two are open and as
/// nothing where one is, and none if a `{`, a `}`, a separator or the end of the input comes
/// first.
///
/// The `<` still open at a token are kept in groups, one for each depth, the depth that the scan
/// from each `<` of the group has reached: the newest group is the shallowest, at depth 1 just
/// after its `<`. Every depth goes down by one at a `>`, and the group that reaches 0 closes
/// there. At a `>>` every depth goes down by two but the shallowest one's, if it is 1, which
/// `>>` leaves as it is; a group that reaches 0 closes there, and one that reaches 1 joins the
/// group left at 1, since the scans of both go on alike from there.
pub(super) fn closing_angles(cx: &Cx<'_>) -> Closings {
    let mut closing = Vec::new();
    // Each group's depth, less `shift`, and its `<`, oldest and deepest first.
    let mut open: Vec<(isize, Vec<usize>)> = Vec::new();
    let mut shift = 0_isize;
    for i in 0..cx.token_count() {
        match cx.kind(i) {
            L_ANGLE => {
                shift += 1;
                open.push((1 - shift, vec![i]));
            }
            R_ANGLE => {
                shift -= 1;
                close(&mut open, shift, i, &mut closing);
            }
            SHR => {
                let shallow = open.pop_if(|(key, _)| *key + shift == 1);
                shift -= 2;
                close(&mut open, shift, i, &mut closing);
                if let Some((_, group)) = shallow {
                    join(&mut open, shift, group);
                }
            }
            L_CURLY | R_CURLY | SEP | EOF => open.clear(),
            _ => {}
        }
    }
    closing.sort_unstable();
    Closings(closing)
}

/// Closes at token `at` the shallowest group, if its depth is 0.
fn close(
    open: &mut Vec<(isize, Vec<usize>)>,
    shift: isize,
    at: usize,
    closing: &mut Vec<(usize, usize)>,
) {
    if let Some((_, group)) = open.pop_if(|(key, _)| *key + shift == 0) {
        closing.extend(group.into_iter().map(|angle| (angle, at)));
    }
}

/// Puts `group` back at depth 1, joining the group already there, if there is one.
fn join(open: &mut Vec<(isize, Vec<usize>)>, shift: isize, mut group: Vec<usize>) {
    match open.last_mut() {
        Some((key, there)) if *key + shift == 1 => {
            if there.len() < group.len() {
                std::mem::swap(there, &mut group);
            }
            there.append(&mut group);
        }
        _ => open.push((1 - shift, group)),
    }
}

#[cfg(test)]
mod tests {
    use rowan::TextRange;

    use super::*;
    use crate::SyntaxKind;
    use crate::lexer::Position;
    use crate::names::Names;
    use crate::stream::Sig;

    /// The `>` that closes the `<` at token `open`, by a scan from it.
    fn scanned(cx: &Cx<'_>, open: usize) -> Option<usize> {
        let mut depth = 0usize;
        for i in open..cx.token_count() {
            match cx.kind(i) {
                L_ANGLE => depth += 1,
                R_ANGLE => depth -= 1,
                SHR if depth >= 2 => depth -= 2,
                L_CURLY | R_CURLY | SEP | EOF => return None,
                _ => {}
            }
            if depth == 0 {
                return Some(i);
            }
        }
        None
    }

    /// Every sequence of `<`, `>`, `>>`, a separator and a name, up to 8 tokens long, and longer
    /// ones that a seeded generator picks, `{` among them, give the same closing `>` either way.
    #[test]
    fn every_angle_closes_where_a_scan_from_it_closes() {
        let kinds = [L_ANGLE, R_ANGLE, SHR, SEP, LOWER_IDENT, L_CURLY];
        let check = |seq: &[SyntaxKind]| {
            let tokens: Vec<Sig> = seq
                .iter()
                .map(|&kind| Sig::virtual_at(kind, Position::START, TextRange::default()))
                .collect();
            let names = Names::new("");
            let cx = Cx::new("", &tokens, 0, &names);
            let found = closing_angles(&cx);
            for (i, &kind) in seq.iter().enumerate() {
                let expected = (kind == L_ANGLE).then(|| scanned(&cx, i)).flatten();
                assert_eq!(found.of(i), expected, "{seq:?} at {i}");
            }
        };
        for len in 0..=8_u32 {
            for mut n in 0..5_usize.pow(len) {
                let seq: Vec<SyntaxKind> = (0..len)
                    .map(|_| {
                        let kind = kinds[n % 5];
                        n /= 5;
                        kind
                    })
                    .collect();
                check(&seq);
            }
        }
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        for _ in 0..2000 {
            let seq: Vec<SyntaxKind> = (0..60)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    // Mostly angles, so that deep nests and `>>` at every depth come up.
                    kinds[[0, 0, 0, 1, 1, 2, 2, 3, 4, 5][usize::try_from(state % 10).unwrap_or(0)]]
                })
                .collect();
            check(&seq);
        }
    }

    /// A chain of `::<`, each `<` left open, is explained in proportion to its length: each
    /// `::` becomes a `.`, and no `<` is closed.
    #[test]
    fn a_chain_of_type_arguments_costs_in_proportion_to_its_length() {
        let text = format!("fn f() {{ x{} }}\n", "::<".repeat(3000));
        crate::foreign::LOOKS.with(|n| n.set(0));
        let parse = crate::parse(&text);
        let fix = &parse.errors()[0].fixes[0];
        assert_eq!(fix.edits.len(), 3000);
        let looks = crate::foreign::LOOKS.with(std::cell::Cell::get);
        assert!(looks < 100 * text.len(), "{looks} looks for {}", text.len());
    }
}
