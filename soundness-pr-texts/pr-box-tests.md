# Expect a box passed by value to be consumed with no clause written

Two nightly Rust tests expected a contract without `consumes Box<…>(b)` to be refused. Since #8210 a by-value `Box` parameter consumes the box by default, as `docs/reference/rust.md` says, so both failed on master.

They now check that the contract verifies without the clause, and that `owns Box<…>(b);`, which would let the caller keep the freed box, is refused. Only `tests/rust_import.rs` changes.

## Checks

- `charon_scalar_boxes_hold_their_value` and `charon_generic_boxes_verify_once_for_every_type` pass on current master
- Not run: the rest of the nightly suite

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
