Design check
- Part: proof expansion (`click expand` output) and the parsing of generated Rust instances (slow part)
- Why this part: in all four cases the proof verified, but the text expansion wrote for it did not
- Fast: no new reads or scans; arm accounting uses the arm kind already recorded for each arm
- Slow: no new search; expansion writes `finish()`, `*slot` and the whole invariant clause, all existing syntax
- Fact-stable: lowering is unchanged
- Failure: unchanged

`click expand` wrote text that did not verify for four fixtures in `design/charon-trial`. Each has its own cause:

- `generic-structs/cells.click`: a generic `impl`'s methods written out at concrete types kept their clause proofs. These are checked on the generic method, so they are now dropped, as they already were for a generic function's instances.
- `vec-values/vecs.click`: a library type behind a reference, such as `Vec<u32>`, was written as a load, which has no written form at that type. It is now written `*slot`, as a program enum already was.
- `result-errors/errors.click`: a C arm enclosing an arm that leaves with `finish()` was written without its own `finish()`. Only an empty arm written as the shared suffix now accounts for its own boundary.
- `inclusive-ranges/inclusive.click`: an invariant of the form `a implies b` lost its antecedent when a back edge's bundle was written as `have`s. The clause is now written whole.

Tests: the nested early return expansion test is extended, and a new gate test covers an implication invariant. Two nightly `click-audit` tests cover the generic `impl` and the `Vec` behind a reference.

Checked on this head:
- expansion audit of the four fixtures: 81 sites, no failures
- gate: 11,074 of 11,075 passed; `charon_core_methods_verify_against_their_library_contracts` hit the 30 s limit under load, and passes alone in 11 s, the same as on master
- nightly expansion tests: 884 passed
- the two new nightly `click-audit` tests: passed
- clippy with `--all-targets`: clean

Not run on this head: the rest of the nightly suite, and the full raise-lower and fact-stability audits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
