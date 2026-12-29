# Read a name at a point as the object it names there

When a local hides a global of another struct type, `at(function.exit, s.b)` read the global's bytes at the local's offset for `b`, so a contract could be verified about the wrong member. The same happened at points before the local's declaration and after its block ends, in contracts and in proof steps. The reading is older than #8178, which fixed the clause and `old(...)` forms.

The name now means the object in scope at the point: the global at the function's entry and exit, and otherwise what the front end's recorded scope says. A point inside the statement that declares the local does not tell which object is meant, and is refused if the types differ.

Not changed: a bare `s.b` in a proof step still takes the local's layout before the declaration, after the block ends and after the return. `at(...)` and `old(...)` read correctly there.

Design check
- Part: parsing a name under `at(point, ...)`; no checking or search changes
- Why this part: the parser picks the struct a member's offset comes from
- Fast: one lookup by name and statement in the scopes the front end recorded; the source layout is built once, only for a function where one spelling names more than one object. Scaling test `contested_names_build_once_and_resolve_by_statement` (8, 32, 128 blocks)
- Slow: none
- Fact-stable: no fact is read
- Failure: "`s` names more than one object in this function, and Click does not know which one it names at `<point>`"

## Tests

Four new mdtests and the scaling test. On master b973d71574 plus this change:

- `scripts/check.sh` passes (11,481 tests), and Clippy is clean.
- Fact-stability and raise-lower audits over the whole mdtest corpus: 0 failing, and the same 39 raise-lower lines as master.
- The 192 `design/` sidecars give the same results as on master.
- Claims about hidden names: 0 of 314 false ones accepted; 47 more true ones verify than on master, none lost.

The nightly suite was not run.


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
