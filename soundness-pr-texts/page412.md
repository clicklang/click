# Row 412: a freed pointer forgotten where branches join

**The problem.** Click accepts this, and a compiler can give another result than the one proved:

```c
int *d = get();
if (c) { drop_at(&d); } else { drop_at(&d); }   /* each frees *d and leaves d as it was */
return d == 0;                                  /* d is indeterminate here */
```

When a proof splits at the `if` and lets the two arms rejoin, Click keeps only what both arms state
through the join. "`d` still points into the freed block" was a fact of each arm, so it was dropped. In
straight-line code, the same use is refused.

**The fix.** While the fact is still known, Click now records the pointer itself as freed:
- when a call or `free` ends a block, every pointer known to equal one into it is marked;
- when an arm learns such an equality only later, it is marked at the join;
- the join keeps both arms' marks. It does the same for a memory cell that either arm left holding a freed pointer
  or the address of a local that has ended.

It uses row 377's marks, so it goes right after 377. It is about 220 source lines.

**What it costs in everyday code.** A pointer that one arm left freed is refused after the join until it is set
again. That includes a correct program that tests the same condition a second time:

```c
if (k) { v = same(d); drop_at(&d); } else { v = 0; drop_at(&d); }
if (k) { u = 1; } else { u = v == 0; }     /* correct: v is freed only when k isn't 0 */
```

Click accepts this today and refuses it with the fix, if the arms of the first `if` rejoin. The way round is to
prove each arm of the first `if` to the end instead of joining them. The C stays as it is.

**Checked against random programs.** 600 random joined `if`s, with a concrete run of each path deciding which are
correct:

| | Accepted today | With row 377 | With this fix |
|---|---|---|---|
| 300 false programs | 20 | 11 | 0 |
| 300 correct ones | 276 | 276 | 276 |

50 of the correct ones copy a freed pointer without using it.
The set has no program that tests the same condition twice, so it doesn't show that loss.

**Still accepted after it, though false:** `d = keep(&t);` where `t` has ended and only the contract of `keep` says
that `d` is `&t`. It needs no join; it is row 297.

**Not known:** joins of C++ `try`/`catch` and Rust `match` weren't tried. Proofs can't rejoin after `&&` with
`branch`, and I found no proof that rejoins after `?:`.
