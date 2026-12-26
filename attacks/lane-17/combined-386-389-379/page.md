# For your decision: one patch for rows 386, 389 and 379

**What it closes.** Three ways to make `click verify` accept a false `separate(...)` claim:

- **386, 389:** while a resource is open in a `with` block, Click counted it next to its own contents, and kept old separations after a write that could make the resource grow over its neighbour.
- **379:** a resource opened before the function's first step was handed back at the exit while its contents were still counted as the caller's.

Rows 313, 346 and 348 stay open. The patch still accepts false programs that use those holes; my larger series closes them.

**What you would notice: some correct proofs stop verifying.** The commonest case is short:

```c
void f(struct vec *n, int *q, int *z) { n->data[0] = 3; }
```

With `owns R(n)` and `requires separate(R(n), memory(*z))`, the proof `with (R(n)) { step(); }` can no longer show `ensures separate(R(n), memory(*z))`. Any write to memory inside the block does this, even one that cannot change what `R(n)` covers. My series accepts this program again.

No example project, existing proof or expected result in the repository had to change. Session 1 found all 33 of its cJSON files still pass (run on an earlier commit with the same source).

| Correct programs, against master | Master accepts | Lost | Gained |
|---|---|---|---|
| Generated sets for ordinary `with` blocks | 3,296 | 211 | 5 |
| Generated sets that resize and swap buffers | 224 | 68 | 26 |
| Session 20's exit programs | 124 | 0 | 66 |

My series accepts 210 of the 211. I have not rebuilt it on this patch yet.

| Lost claim | Way round (tested) |
|---|---|
| Separate from `*z`, which the function does not own | Add `owns *z`: worked for 123 of 128. Or claim it about the resource as it was at entry. Neither suits a caller who cannot give `*z` up. |
| Separate from memory the function does own, about the resource at an earlier point | State it before the block opens: worked in all 50 programs tried |
| `separate` or `contains` inside the block after a call or write | Close the block, open a new one, claim it there |
| `contains(R(n), memory(*z))` required at entry, wanted after the block | **None found** |
| `contains` of part of a range after its size was written | `contains_trans` from `click::separation` |
| Size known only as a number | `have *n == 1` first |

**False programs.** None is newly accepted, out of 622 in my generated sets, 510 that resize and swap buffers, and session 20's 362 (35 accepted by master, now 0). Sessions 20 and 26 attacked an earlier commit with the same source and found nothing the patch newly accepts.

**Size.** 324 source lines added and 139 removed, in three commits; 13 new mdtests. Three existing Rust test files were edited only to pass a new argument.

**Tests.** On master `480d04b0b0`: 11,259 of 11,261 unit tests, all mdtests, all example projects and Clippy pass. The other two tests hit their 30-second limit on my machine. They pass when run alone, and are no slower than on master: 18 to 27 seconds of CPU time either way. On a busy machine master goes over 30 seconds too. I did not run the whole suite on plain master.
Master has moved since; the patch applies cleanly to `a6a996597e` and the gate is rerunning there.

**The choice.** Merge this now and accept the lost proofs until the series lands, or wait and merge the two together. I'd wait: nothing in the repository needs this sooner, and the series removes nearly all of the loss. Waiting leaves the three holes open until then.
