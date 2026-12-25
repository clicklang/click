Title: Keep loop invariants about values of unknown size after the loop

A loop invariant `*p == x` with `p: &mut T` was proved inside the loop and then dropped after it, so a true `ensures *p == x` was refused. `Option<u32>` was affected too.

After a loop, only facts that can be written back as Click source and read in again are kept. Reading names a `T` read by the last change to its whole object. Writing back compared recorded writes and fixed widths, so it found no spelling. Both directions now use one lookup, `ProgramPoint::parameter_read_version`.

**Scope:** if the loop writes any other object, `*p: T` is still lost at the back edge, as on master. That has a separate cause.

**A visible difference in failing proofs:** some hand-written proofs that master refuses with an ordinary "could not establish" now stop with "kernel proposition has no recorded Click surface form". Master already does this for `u32`; the change lets `T` reads reach the same search. Both versions refuse these proofs.

**Tests**
- `rust_loops_keep_invariants_about_values_of_unknown_size` fails without the change and passes with it.
- `a_read_of_unknown_size_is_spelled_without_walking_later_stores`: the lookup costs the same after 4, 16, 64 and 256 later stores.
- 93 false claims about generic loops are still refused, and 24 expanded proofs replay.
- `scripts/check.sh --no-fail-fast` passed (11,009 tests) before the loop test was shortened and the scaling test added; both were then run by name.
- Raise-lower and fact-stability audits over `mdtests/`, run with both this change and the type-parameter arithmetic change applied: no new failures. `mdtests/` has no Rust, so I also audited about 150 small Rust programs: 0 failures.

**Not run:** the C++ suites (they need LLVM 19.1.7, this machine has 19.1.1) and the full nightly suite. Clippy reports five findings, all in code already on master.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
