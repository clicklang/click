Expanding a proof failed when a call's argument was computed from variables. For example, `at(n - i)`, where `at` requires `0 < m`:

```c
int at(int m) { return m; }
int word(int n, int i) { return at(n - i); }
```
```
int32 at(int32 m) { requires 0 < m; ensures result == m; }
int32 word(int32 n, int32 i) {
    requires 0 <= i and i < n;
    ensures result == n - i;
}
```

The proof itself verifies. Its expansion printed the callee's requirement without saying that `n - i` is `int32` arithmetic, so the printed proof did not read back.

- An argument computed with `+`, `-` or `*` now prints its machine type, `0 < ((n - i) as int32)`, unless the printer already shows it.
- The signed low word of a 64-bit value inside `to_integer` now prints as `(x as int32)`.

These change only how proofs are printed, not what is accepted. They fix three claims in the nightly expansion audit: `a_call_reads_a_written_range_at_an_offset.md` 30:1, and `a_signed_sum_over_a_narrowed_long_is_stated.md` 21:5 and 28:5. Two gate tests expand such proofs and check them again.

**Checks.** `scripts/check.sh` passes. The full expansion audit has 0 site failures in 32,682 and 1 claim failure, `a_pointer_into_a_returned_struct_reads_its_values.md` 41:5, which has a separate fix. The nightly `surface_synthesis` and `expansion_tests` pass 580 of 581. The failure, `verified_output_frame_rule_expands_without_geometry_discovery`, comes from #7869 and is being handled separately. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
