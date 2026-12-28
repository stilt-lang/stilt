//! A builder of green trees, which shares the small parts of a tree that are equal, as
//! `rowan`'s builder does: a token with its kind and text, and a node of at most three
//! children, all of them shared.
//!
//! `rowan`'s keeps no hash of what it shares, so each time its table grows it hashes every node
//! again, down to its tokens. In a tree as deep as it is long, such as that of `a.f().g()…`,
//! that costs the square of its length. A shared child is the only one of its value, so here
//! its address stands for it, and nothing goes down the tree.

use rowan::{GreenNode, GreenToken, NodeOrToken};
use rustc_hash::FxHashMap;

use crate::SyntaxKind;

/// The most children of a node that is shared.
const SHARED: usize = 3;

/// A child of a node being built, and whether it is shared.
type Child = (NodeOrToken<GreenNode, GreenToken>, bool);

#[derive(Default)]
pub(crate) struct Builder<'t> {
    tokens: FxHashMap<(SyntaxKind, &'t str), GreenToken>,
    /// The nodes shared, by their kind and their children's addresses, 0 for one they lack.
    nodes: FxHashMap<(SyntaxKind, [usize; SHARED]), GreenNode>,
    /// The nodes open, each with the place of its first child among `children`.
    open: Vec<(SyntaxKind, usize)>,
    children: Vec<Child>,
}

impl<'t> Builder<'t> {
    /// Starts a node, which what follows goes into until it finishes.
    pub(crate) fn start(&mut self, kind: SyntaxKind) {
        self.open.push((kind, self.children.len()));
    }

    /// Adds a token to the node started last.
    pub(crate) fn token(&mut self, kind: SyntaxKind, text: &'t str) {
        let token =
            (self.tokens.entry((kind, text))).or_insert_with(|| GreenToken::new(kind.into(), text));
        self.children.push((token.clone().into(), true));
    }

    /// Finishes the node started last.
    pub(crate) fn finish(&mut self) {
        let (kind, first) = self.open.pop().expect("a node started");
        let key = self.key(kind, first);
        let mut children = self.children.drain(first..);
        let mut build = || GreenNode::new(kind.into(), children.by_ref().map(|(child, _)| child));
        let node = match key {
            Some(key) => self.nodes.entry(key).or_insert_with(build).clone(),
            None => build(),
        };
        drop(children);
        self.children.push((node.into(), key.is_some()));
    }

    /// What identifies the node of `kind` whose children start at `first`, if it is shared.
    fn key(&self, kind: SyntaxKind, first: usize) -> Option<(SyntaxKind, [usize; SHARED])> {
        let children = &self.children[first..];
        let mut addresses = [0; SHARED];
        if children.len() > SHARED {
            return None;
        }
        for (address, (child, shared)) in addresses.iter_mut().zip(children) {
            if !shared {
                return None;
            }
            *address = match child {
                NodeOrToken::Node(node) => std::ptr::from_ref(&**node).addr(),
                NodeOrToken::Token(token) => std::ptr::from_ref(&**token).addr(),
            };
        }
        Some((kind, addresses))
    }

    /// The tree, once its root has finished.
    pub(crate) fn tree(mut self) -> GreenNode {
        match self.children.pop() {
            Some((NodeOrToken::Node(root), _)) if self.children.is_empty() => root,
            _ => unreachable!("a tree has one root"),
        }
    }
}

#[cfg(test)]
mod tests {
    use rowan::{GreenNodeBuilder, NodeOrToken};

    use super::Builder;
    use crate::SyntaxKind::{self, *};

    /// The tree that both builders make of the same calls, drawn at random, is the same, with as
    /// many nodes and tokens of its own.
    #[test]
    fn it_builds_and_shares_what_rowans_builder_does() {
        const KINDS: [SyntaxKind; 3] = [BLOCK, CALL_EXPR, NAME];
        const TEXTS: [&str; 3] = ["a", "b", "ab"];
        let mut state = 0x9e37_79b9_u32;
        let mut next = move |below: u32| {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state % below
        };
        for _ in 0..300 {
            let (mut ours, mut theirs) = (Builder::default(), GreenNodeBuilder::new());
            let mut depth = 0;
            for step in 0..60 {
                if step > 0 && next(3) == 0 && depth > 1 {
                    ours.finish();
                    theirs.finish_node();
                    depth -= 1;
                } else if step == 0 || next(2) == 0 {
                    let kind = KINDS[next(3) as usize];
                    ours.start(kind);
                    theirs.start_node(kind.into());
                    depth += 1;
                } else {
                    let (kind, text) = (LOWER_IDENT, TEXTS[next(3) as usize]);
                    ours.token(kind, text);
                    theirs.token(kind.into(), text);
                }
            }
            for _ in 0..depth {
                ours.finish();
                theirs.finish_node();
            }
            let (ours, theirs) = (ours.tree(), theirs.finish());
            assert_eq!(ours, theirs);
            assert_eq!(distinct(&ours), distinct(&theirs));
        }
    }

    /// How many nodes and tokens a tree holds, each shared one once.
    fn distinct(root: &rowan::GreenNodeData) -> usize {
        let mut seen = std::collections::HashSet::new();
        let mut left = vec![root];
        while let Some(node) = left.pop() {
            if !seen.insert(std::ptr::from_ref(node).addr()) {
                continue;
            }
            for child in node.children() {
                match child {
                    NodeOrToken::Node(n) => left.push(n),
                    NodeOrToken::Token(t) => {
                        seen.insert(std::ptr::from_ref(t).addr());
                    }
                }
            }
        }
        seen.len()
    }

    /// A chain of calls, whose tree is as deep as it is long, is read in a time that grows with
    /// it: hashing each node again down to its tokens would take several seconds here.
    #[test]
    fn a_long_chain_of_calls_is_read_in_linear_time() {
        let read = || {
            let text = format!("const X: i64 = 1{}\n", ".max(2)".repeat(20_000));
            let started = std::time::Instant::now();
            let parse = crate::parse(&text);
            let took = started.elapsed();
            assert_eq!(parse.errors(), []);
            took
        };
        // A tree this deep is dropped by as deep a recursion.
        let deep = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(read);
        let took = deep.expect("a thread").join().expect("the chain is read");
        assert!(took.as_secs_f64() < 2.0, "{took:?}");
    }
}
