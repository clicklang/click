Assigning to a Rust parameter that the function also borrows updated the parameter's recorded value but not its memory, when its type is an enum or a library value (`Option`, `Result`, `Vec`, a program's own enum). A borrow reads the memory, so it saw the value from before the assignment, and Click accepted false claims:

```rust
pub fn f(mut a: Option<u32>, y: Option<u32>) -> Option<u32> { a = y; let q = &a; *q }
```

verified with `ensures result == a` (the old value) and refused `ensures result == y`. The same happened through `take()`, through a call that reads the borrow, after `match`, when only one arm assigns, and for a `Vec` that is moved out, assigned again and then measured.

The assignment now also writes the parameter's memory, through the helper that other writes to a local already use. It does so only when the block belongs to the call's frame, which for these types means a parameter whose address the body takes. A borrowed `let` local was already an object in memory and was right before. An unborrowed one keeps the old path: writing to its block would make each assignment a memory write that a proof has to separate from other memory, and `design/charon-trial/owned-options/slot.click` would stop verifying.

Design check
- Part: memory (fast)
- Why this part: an assignment changes memory on every step; no search can recover a write that was not recorded.
- Fast: the write is keyed by the parameter's own slot and block; it scans no facts, states or resources. No new scaling test: the added call is the one existing local writes make.
- Slow: nothing added
- Fact-stable: no fact is read to choose the stored value or its place
- Failure: a claim about the replaced value is an ordinary unclosed goal

Tests: `a_borrow_after_a_rust_assignment_reads_the_new_value` verifies ten forms and refuses a false claim for three of them. It is a Rust import test because mdtests cannot hold Rust.

Checks: on 7cd2653e01, before merging later master:
- Gate: 11,126 of 11,127 pass. `charon_core_methods_verify_against_their_library_contracts` hit the 30 s limit under load, as it does without this change, and passes alone in 12.8 s.
- Clippy: one error, already on master, at `src/surface/tests/expansion_tests.rs:32826`. It keeps Clippy from checking that test target.
- Nightly `rust_import`: 584 of 590 pass. The six failures are on master too: three in `Stack::pop` proofs, one in `generic_traits`, two in `parity`. The rest of nightly was not run.
- 274 `design/charon-trial` and `examples` sidecars give the same result as master, with a 100 s limit on each.

Not covered, because the Rust front end does not support the forms I tried: `mem::replace`, `mem::swap`, `String`, `if let` through a borrow, and a borrowed `Option<Box<u32>>`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
