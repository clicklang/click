# Keep a separation when a resource owns its struct whole

`separate(...)` and `contains(...)` facts about a resource should survive a write that cannot change what the resource covers. Since #7927 they were lost for any resource that owns a struct with one clause and reads its extent from a field that is not the first:

```c
struct h { int cap; int len; };
void f(struct h *p, int *d, int *q, int *z) { *q = 1; }
```

With `resource vec(p: struct h*, d: int32*) { owns *p; owns d[0..p->len]; }`, `separate(vec(p, d), memory(*z))` was refused after the store to `*q`. An ordinary linked list had the same problem. No false claim was accepted because of this.

## The fix

#7927 keeps these facts only when the resource owns every cell its extent is read from. That check looked for an owned range starting exactly at the cell, so `owns *p` did not count as owning `p->len`. It now looks for an owned range that contains the cell.

## Design check

- Part: compiled resource definitions (fast).
- Why this part: whether a body owns what its extent is read from is decided once, when definitions are installed.
- Fast: one ordered lookup per read, by root pointer and byte offset, among the ranges of that body only. No new scaling test; the one for layered footprints still passes.
- Slow: no new search.
- Fact-stable: reads only the definition, no facts. The audit gives the same failures and refusals as master.
- Failure: the existing "could not establish `separate(...)`" message.

## Known limits

#7927 made other true claims fail, and this does not fix them:

- a claim across a write made while the resource is open, for a resource without fields;
- a claim about an earlier point, such as `at(function.entry, l)`, that was not proved at that point;
- an extent read from an array element, as in `owns p[0..4]; owns d[0..p[2]]`, after any write.

## Testing

Two new mdtests: one must-verify, and one must-fail where the resource only views the struct.

Against master 7cd2653e01:

- 1,724 programs with true separation claims: 212 more verify and none is lost. 115 are still refused; ten of those are rightly refused.
- 1,766 soundness attack programs: every verdict is the same.
- `click audit fact-stability` and `click audit raise-lower` over the repository: the same failures as master.
- 11,121 unit tests, the gate mdtests and the example projects pass.

Clippy and the nightly suite were not run locally.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3
