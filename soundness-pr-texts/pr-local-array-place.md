# Keep both additions when naming a place in a local array

A write through a pointer into a local array failed with an internal error when the pointer was moved and then indexed while something was viewed:

```c
unsigned char B[16];
unsigned char *z = B + 8;
z[k] = 1;
```

with `Click could not express the requirement for implicit proof search`. `*(B + 8 + k) = 1`, `memset(B + 8 + k, 0, 1)`, a call given `B + 8 + k`, and `z = B + k; z++` failed the same way.

The write must be separate from the views, and Click states that before proving it. It wrote the place as `&B[8 + k]`. That is one addition, the address was made with two, and the two lower to different terms, so Click refused its own statement. The place is now written as `(B + 8) + k`, following the address as it was built. An address made with one addition is written as before.

## Design check

- Part: raising an address to its Surface form (fast)
- Why this part: every generated requirement about a local array's place is written here
- Fast: reads the address's own offset tree, one addition at a time; no facts or resources are read. `named_element_pointer` already does this for other objects
- Slow: not touched; expansion writes the new form
- Fact-stable: no lowering changes
- Failure: unchanged

## Tests

- mdtest `a_write_through_a_pointer_into_a_local_array_is_apart_from_a_view.md`: two stores, a `memset` and a call. Each of the four functions fails on master.
- `a_store_after_two_additions_to_a_local_array_expands_without_search`: the expanded proof verifies without search.

Run on this commit, which is directly on master 5976a08b98:

- `scripts/check.sh` passes (11,495 tests), and Clippy with warnings denied is clean.

Run with the same change on the earlier master 6b8974c502, compared with that master:

- All 9,646 mdtests and examples: the only verdict that differs is the new mdtest, which now passes.
- 11 sets of generated and handwritten programs: 4 more correct ones verify, none is lost, and nothing false is newly accepted.
- `scripts/audit.sh raise-lower` and `fact-stability`: the same failures and records as master.
- `cargo nextest run --lib -E 'test(/scaling_tests/)'`: 2,573 tests pass.

The 192 `.click` files under `design/` give the same verdicts and messages with a build of this commit as with master 6b8974c502; 164 verify.

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
