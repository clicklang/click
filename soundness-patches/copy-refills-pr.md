Title: Let a copy of written bytes refill borrowed memory a call lost

A function that holds `owns uninitialized(r)` and loses bytes of `r` to a call must write them again before it returns (#8007). Doing that with `memcpy` was refused, though the copied bytes were all written. This PR accepts it. No contract changes.

Design check
- Part: the effect of a call whose contract promises equal bytes, in the kernel (fast)
- Why this part: the call's step is where the source is known to be written
- Fast: one lookup of the destination in the map of lost bytes, then the source's values one by one, at most the existing evidence limit. `a_copy_over_lost_bytes_visits_only_its_own_source` (8 to 512 other losses, 32 to 256 values)
- Slow: none
- Fact-stable: no lowering changes
- Failure: unchanged; a copy that does not fill the lost bytes leaves #8007's refusal, and a source with unwritten bytes keeps its own

```c
#include <string.h>
void take(int *a);
void rewrite(int *a, const int *x) { a[0] = 1; a[1] = 1; take(a); memcpy(a, x, 8); }
```

```click
extern void take(int32* a) { consumes a[0..2]; produces uninitialized(a[0..2]); }
void rewrite(int32* a, const int32* x) { owns uninitialized(a[0..4]); views x[0..2]; }
```

A contract that promises equal bytes, as `memcpy`'s does, already counted a local destination as written when the source is. Now such a copy also clears the record of bytes a call lost at the destination, if it covers all of them and every value of the source was written. The destination still does not count as readable afterwards: heap memory takes its type from the source, so a typed read of it is another question.

Still refused, though correct:
- a copy through another pointer that only the facts make equal to the lost one; finding it would add an alias walk to every such copy
- lost bytes filled piece by piece, by several copies or by a copy and a store
- a loss or a copy whose length is not constant

## Checks

On this branch, with master daa0c4393e:
- `scripts/check.sh` passes: 11,200 unit, API and proof tests, Charon's included, and the 5 fixture suites. Clippy reports nothing.
- 9,718 programs written for earlier holes, compared with that master: 2 more correct ones accepted, no other verdict changed.
- 32 programs written for this change: 8 more correct ones accepted. The 22 false ones are refused, among them copies that are too short, shifted, from unwritten bytes, on one branch only, to another buffer, or followed by a second loss.
- The fact-stability and raise-lower audits show exactly the failures of that master: 1 and 128 records.

Size: 49 lines added and 18 removed in `src` without scaling tests, one scaling test, 3 new mdtests.

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43KQjZ8S7h38ySBg1xz
