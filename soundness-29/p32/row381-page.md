# Row 381, with the stored-block fix: a block that a call says it replaced

```c
int *n = renew(p);      // takes the block at p, ensures result != p
if (q == 0) ...         // q was p, so it points into a freed block
```

**What it closes.** The contract says the block at `p` didn't come back, but Click doesn't read that when it
decides what the call freed. So `q` stays usable. With the fix, using it is refused.

It also covers a call that takes two blocks and says it gave back the second: the first counts as freed.

**It comes with a second fix.** On master, when a call frees a block and also stores a pointer in memory, Click can
forget which block the stored pointer names, and refuses correct code such as `put(a, p, q); drop(a[0]);`. Row 381
alone would have made that happen more often.

**Size:** 138 net source lines, 78 for row 381 and 60 for the stored-block fix.

**Correct programs lost:** none known. An early build lost 2 of 107 in one worker's set, both parking a block in a named
abstract resource and taking it back. They verify again. If the resource doesn't name the block, the old pointer is refused.

**Correct programs gained**, all by the stored-block fix. In one worker's larger set, 102 more verify (measured on an
earlier version, 4bcd7e0a38). In its saved set, 2 more do:
- `T_free_after`: one call frees a block and sets `b[0]` to 7, a second call frees another block, and `b[0]` is still 7.
- `T_s_in`: a helper frees a block and only reads `b[0]`, and `b[0]` is still what it was.

**Still accepted after it, though false:**
- A call that only views `a[0]` and takes the block `a[0]` points to, when the contract writes the block out as
  `consumes p[0..4]; consumes allocation(p, 16);` (row 435, on master too). Using `a[0]` afterwards is accepted. With
  the block named by a resource, as in `consumes block(p)`, it's refused.
- The block sits in a resource that has a `field` (row 421).
- The contract states the difference between addresses: `address(result) != address(x)`.
- The contract doesn't say whether the returned block is the old one. The old pointer then stays usable while the
  returned block lives. A small follow-up refuses it once that block is freed.
- After the follow-up: if the call returns several blocks that the old one may be, nothing is recorded, and the old
  pointer stays usable even after they are freed.
