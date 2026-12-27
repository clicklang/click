# Row 403: a new block that Click cannot see

**The hole.** #8079 made Click refuse `q == n` when `n` is a new block and `q`
may be a pointer kept from a freed one. It missed a new block hidden in a
resource, read out of one by a call, or replaced in a loop. With a hidden block,
Click proved that a complete program returns 7; `gcc -O3` returns 1.

**The fix.** Click now remembers that a hidden new block may exist. From then
on, a pointer that a call returned or that is read from changed memory counts
as possibly new, and comparing it with a pointer Click knows nothing about is
refused.

**What it costs.** No repo file changes result (9,498 files). It refuses 4 of
2,524 correct test programs, all with a local assigned in a loop that allocates.
None of 675 false test programs is accepted. Both counts were made one commit
before the final one, which only stops counting proof procedures.

| refused now | way round |
|---|---|
| `h->next == q` after lending the list `h` | `views q->next;`, unless `q` may be in the same list |
| a local that a loop with `malloc` assigns, compared after it | `invariant z == p;` |
| `b->n == q` after a call that keeps `b->n` equal | read `b->n` into a local before the call |
| a pointer in a box kept folded two resources deep across the call | read it, or compare, before the call |
| a pointer from memory the function kept, loaded in a loop or kept across a loop of such calls | compare before the loop; no other way found |

**Still open.** The same comparison inside a function that is only given the two
pointers is row 401, a separate choice. A new block stored in an array and read
back at an unknown index (`a[k] == q`) is row 405. One narrow form stays accepted:
a contract that says a new block starts exactly at an address the caller passed
in, such as the end of its own block (`ensures result == t`).
