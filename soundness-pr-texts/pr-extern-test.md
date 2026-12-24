The nightly test `verified_output_frame_rule_expands_without_geometry_discovery` fails since #7869. Its second half expects a refusal that no longer happens:

```c
int *wrap(int *p);   // extern: consumes cell(p), produces cell(result)
int caller(int *p, int *q) {   // also owns *q
    int *h = wrap(p);
    return 0;
}
```

Accepting this is right. A function given only `cell(p)` cannot return a cell the caller still owns, and Click reports the external contract as an assumption. The earlier refusal was not consistent either: writing `owns cell(q)` in place of `owns *q` already verified. #7869 keeps an ownership index up to date when a resource is expanded, so the check now has what it needs to answer.

The test now expects the program to verify, with the caller's `*q` unchanged across the call. It also expects two refusals: a false claim about `*q`, and an external output stated to be the caller's own cell.

Tests only; no verifier change.

**Checks.** The updated test passes on this commit. The full gate, Clippy and the rest of the nightly suite were not run, since only this one nightly test changes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
