Design check
- Part: which pure functions read memory (definition validation, fast) and raising a pure call's array argument (slow)
- Why this part: #7808 added both decisions there, and each was too broad in one case
- Fast: one name match per function without a body, against the table lowering already uses; no new scan, so no new scaling test
- Slow: no new search; expansion writes the existing `at(point, p)` form
- Fact-stable: lowering is unchanged; the fact-stability audit has the same single failure as master
- Failure: unchanged

#7808 made nine nightly Rust tests fail by refusing true claims. There were two causes, and both also affect plain C.

**Functions of a slice's length or address were refused.** A function without a body that takes an array or slice is assumed to read its memory. That included the built-in slice operations such as `slice::len` and `slice::as_ptr`, which use only the slice's pointer and length. `function width(s: Slice<uint8>) -> uint64 { slice::len(s) }` was refused with "reads memory through a pointer not carried by its array parameter". Operations that lowering reads as the kernel's slice operation, by the existing `is_slice_operation` table, are now exempt. Every other function without a body is still assumed to read memory. This fixes the three `rust_slice` tests.

**Expansion named the wrong bytes after a pointer was reassigned.** Once `p` changes, its earlier value is written `old(p)`, but `f(old(p))` means the bytes at function entry. Expansion now names the point the bytes were read at, for example `first(at(loop(0).head, p))`. This fixes the six Adler tests.

Tests in the gate:
- a function of a slice's length or address keeps its value across a store and verifies
- a function that uses the length and also reads a byte must still change with a store, so claiming otherwise is refused
- a call through a reassigned pointer expands to text that verifies

Checked on this head:
- the nine failing tests and 13 related ones: 22 passed
- gate: 11,080 of 11,081 passed; `charon_core_methods_verify_against_their_library_contracts` hit the 30 s limit under load, and passes alone in 11 s
- nightly expansion tests: 886 passed
- clippy: clean apart from one needless borrow in `memory_reasoning.rs`, which is already on master

Checked before the last merge with master, with the same verifier change:
- raise-lower audit: 125 failures, against 129 on master over the same files. One is newly listed: in the new length test, `half(...) == slice::from_raw_parts(p + 1, n - 1u64)` is written but does not lower back. The version before #7808 has the same gap. Master refuses that file, so it was not audited there. Expansion of that file verifies.
- fact-stability audit: the same single failure as master

Not run: the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
