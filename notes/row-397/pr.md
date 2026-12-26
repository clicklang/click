# Check named memory clauses as the memory they name

Since #8051 a function can name a memory clause, as in `owns a: *p`. Checks that look for
memory clauses by their shape skipped a named one, so Click verified functions that:

- return bytes they left unwritten as written memory (`consumes a: *p; produces b: *p`
  around a call that hands `*p` back `uninitialized`);
- borrow one place and return another (`owns x: p->q[0..1]`, where the body reassigns
  `p->q`);
- read memory the contract says may be unwritten (`owns a: uninitialized(*p)`).

In each case a caller could then read unwritten or given-up memory with no error.

The checks now look through the name: at function entry, at exit, and where one place
returned twice is refused. A borrowed named memory clause is read at entry, as an unnamed
one is. `ResourceClause::without_name` does this in one place.

Names on memory parse only in a function's own `owns`, `consumes` and `produces`, so
`views`, loops, resource bodies and contract definitions are not affected.

## Tests

Five new mdtests: four refused programs and one correct one. No existing test changed.

On 31f1eb2458: the fast suite, 11,282 of 11,282; the Rust import tests with Charon, 103 of
103; 60 examples. linux-rbtree and the nightly suite were not run.

`cargo clippy --all-targets -- -D warnings` fails on master itself (`collapsible_if` in
`verification.rs`, unused code in the equality graph and memory index). With those two lints
allowed it is clean with this change.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JH6tR73ErvGmvyHSt
