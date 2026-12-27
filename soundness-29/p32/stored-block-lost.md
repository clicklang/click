# The stored-block defect: what it is and how it is fixed

This replaces an earlier note with two mistakes. It said the fix needs a new kind of fact, and it gave
`frees2` as a second correct program that master refuses. That refusal is right: `frees2`'s contract doesn't
say that the cell keeps its value.

**Defect.** A call frees one block and stores another in a cell. The caller owns the block named by that
cell, but a later use of the cell is refused with a missing resource fact.

**Cause.** A read is named by the last point where its bytes may have changed. All pointers passed in by the
caller share one storage bucket, because any two of them may be equal. When a call ended a block, that
counted as a change to every cell in the bucket, so the cell's name after the call wasn't the one in the
returned resource.

**Fix.** The callee held the block it ended, and ending a block changes no byte of another. So the cell keeps
the name it got from the call's effect.

**Why that is safe.** The kept name is the one after everything the callee may have written, never one from
before the call. A cell the call rewrote doesn't get its old value back, and a cell inside the ended block is
refused because its block is gone. It applies only if the call may write memory its contract doesn't name, or
its named ranges cover the whole ended block.

**Rejected.** Asking where a pointer sits in the bucket: two pointer arguments have different origins even
when they are equal, so that would keep names it shouldn't.
