# Lane 29, handoff

## Row 537: an `extern fn` silent about an owned argument

Branch `claude/soundness-29-owned-arguments-need-a-clause`, one WIP commit on master 953374e019.

Built:
- `rewrite_function` in `rust_reference_authority.rs` checks each hand-written `extern fn`. A by-value `Box`, `Vec`, `VecDeque`, `Option`, `Result`, owning enum or struct, or `T` without `Copy` needs a clause naming it. Scalars, `Copy` types, references and results do not.
- A struct whose drop runs a destructor contract (a `Box` or `Option<Box>` field) needs a clause at each owning field. `consumes m::S(w)` expands to nothing for such a struct, so it does not count.
- The message prints the clause a verified function would get by default.
- Docs sentence in `docs/reference/rust.md`, a unit test, a live import test and the fixture `extern-owned-arguments` with its capture.

Checked by hand with a debug build of the same rule (before a last work-count edit in `uses`):
- Silent contracts are refused for every owning type above that the importer supports. Their twins with a clause verify.
- 179 checked-in Rust sidecars. 162 verify; the other 17 stop. 4 need a Cargo build, 8 have no configured source when run alone, and 5 fail in the proof: `arithmetic`, `frozen`, `loops`, `sum`, `vec-owner-contents/vecs`. None of the 17 names the new rule. The 17 were not compared with a build of master.
- `composable-drop/slot.click` verifies as it is. Its `drop_glue(self)` line no longer meets the rule, so it was not edited.

Left:
- The unit test has never run: the scaling test beside it did not compile. That test is taken out and kept as `row537-scaling-test-does-not-compile.patch`; it needs the program crate's `InterfaceType`, and `with_rust_field_type` is private to that crate.
- The import test failed once because the fixture had no capture. The capture is now committed; the test has not been run again.
- `scripts/check.sh`, Clippy, audits, design and examples comparison, lane 23's attack, PR text.
- Not tried: a silent `contract fn`.

## Row 582

Merged as #8301. Lane 23 found one correct shape lost: C tests a search result for null although the contract says it is never null, and on that impossible path null counts as being in the block. A contract that also allows null avoids it.
Still accepted, by its report: a place reached through a bound pointer (`exists q { q == a and result == q }`), and contracts that also allow null.

## Row 500

`design500.md` is the agreed design. It waits for the user's yes, and for #7710 and row 489. `t500.patch` and `t500s.patch` are the experiment, `held by` only; not for merging.
