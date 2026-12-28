# Row 423: may Click remember that a local may hold a new block after a loop or an `if`?

**Problem (on master today).** After a loop or an `if`, Click knows an assigned local only as "some pointer". It forgets that it may be the block just allocated, and accepts comparing it with a pointer that may be stale. Click has proved a result that Clang's optimized program gets wrong.

**Fix.** Mark such locals. For an `if`, a local is marked when an arm leaves the new block in it (18 lines). For loops there are three choices:
1. **Follow each pointer** through the body, and mark only what the new block can reach.
2. **Simple rule (recommended):** if the body can pick up a new block's pointer at all, every pointer local it assigns is marked.
3. **Stricter simple rule:** as 2, but any call in the body counts too.

| | Today + row 419 | 1. Follow | **2. Simple** | 3. Stricter |
|---|---|---|---|---|
| Code for loops | none | 469 lines | **218 lines** | 218 lines |
| Correct random programs accepted, of 1,006 | 521 | 876 | **876** | 703 |
| List and builder programs accepted, of 15 | 11 | 10 | **10** | 10 |
| Everyday loops lost, of 40 | none | 0 | **3** | 15 |
| Wrong loop and join programs refused | no | all but one | **all but one** | all but one |

- The exception keeps the pointer as an integer: already a documented gap.
- The numbers go up because choices 1 to 3 also replace a coarser test on master that refuses correct programs.
- Choice 2 loses loops where a second local takes the new block, as in `w = m; z = q;`; `invariant z == q` fixed the one tried.
- Every choice loses two locals that may each be the new node or the caller's, compared with each other.
- Cost: once per loop, while its starting state is built, only if a new block exists.
