# Row 381, with the stored-block fix: a block that a call says it replaced

```c
int *n = renew(p);      // takes the block at p, ensures result != p
if (q == 0) ...         // q was p, so it points into a freed block
```

**What it closes.** The contract says the block at `p` didn't come back, but Click doesn't read that when it
decides what the call freed. So `q` stays usable. With the fix, using it is refused.

**It comes with a second fix.** On master, when a call frees a block and also stores a pointer in memory, Click can
forget which block the stored pointer names, and refuses correct code such as `put(a, p, q); drop(a[0]);`. Row 381
alone would have made that happen more often.

**Size:** 86 net source lines, 26 for row 381 and 60 for the stored-block fix.

**Correct programs lost:** none known, in about 600 tried by three workers.

**Correct programs gained**, all by the stored-block fix. In one worker's larger set, 102 more verify (measured on an
earlier version, 4bcd7e0a38). In its saved set, 2 more do:
- `T_free_after`: one call frees a block and sets `b[0]` to 7, a second call frees another block, and `b[0]` is still 7.
- `T_s_in`: a helper frees a block and only reads `b[0]`, and `b[0]` is still what it was.

**In the run with all these rows, four correct programs are lost, all because of row 380:** a call keeps a list in
something Click can't look into, and the old pointer is then used or compared (`abs_inside_box`, `abs_not_mentioned`,
`abs_put_get`, `store_abstract`). They are on row 380's page.

**Still accepted after it, though false:**
- The contract states the difference between addresses: `address(result) != address(x)`.
- The contract doesn't say whether the returned block is the old one. The old pointer then stays usable while the
  returned block lives. A small follow-up refuses it once that block is freed.
- After the follow-up: if the call returns several blocks that the old one may be, nothing is recorded, and the old
  pointer stays usable even after they are freed.
