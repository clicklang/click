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

On eb3275631c: Clippy; the fast suite, 11,275 of 11,275; the Rust import tests with
Charon; 60 examples. linux-rbtree and the nightly suite were not run.
Rebased on 0d0c68bf37 (#8054): it compiles and the new tests behave the same; the full rerun is in progress.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JH6tR73ErvGmvyHSt
