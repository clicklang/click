# Two changes waiting for approval

Saved here so they are not only on one machine. Neither is applied on this
branch, and no pull request is open for them. They touch different files and
apply in either order; both apply to master `7cd2653e01`.

**`0001`** (commit `63898e66b0`, made on `5e1a9ab2b9`) changes
`src/kernel/primitives/integer.rs`: looking up an interned application no longer
charges for comparing its key with an existing entry. That charge depended on
what other threads had interned, so a proof's measured work varied from run to
run. It adds a scaling test. Run on `63898e66b0`: `scripts/check.sh` passed
(11,014 + 5 tests) without the Rust/Charon tests; unit and scaling tests
including nightly ones, 12,541 of 12,544, with the 3 failures also on the same
master without the change; Clippy clean with
`clippy::needless_borrows_for_generic_args` waived, which master itself failed.
The flaky scaling test failed 7 of 10 runs without the change and 0 of 10 with
it. **Owed:** the Rust/Charon tests, and the audits, which were not run on this
commit.

**`0002`** (commit `c9deac1a31`, made on `7cd2653e01`) changes one nightly test in
`src/surface/tests/contract_tests.rs`. Since `46a9cffe93` (#7917) a `viewable` fact
at the current program point is printed without `at(function.entry, ..)`; the test
now expects that text exactly. It changes a checked-in expectation. Run: that
test, 3 of 3, and rustfmt on the file. **Owed:** Clippy and `scripts/check.sh`.
