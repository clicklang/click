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
- the join keeps both arms' marks;
- the join remembers its two arms. When a pointer is later read from a memory cell, Click asks what each arm left in
  that cell, and refuses the use if one of them left a freed pointer or the address of a local that has ended.

It uses row 377's marks, so it goes right after 377. It adds 488 source lines and removes 25.

An earlier version of the fix (ec029762bb) still accepted two shapes, which lane 17 found. Both are refused now:

```c
if (p == d) { free(d); } else { free(d); p = 0; }  return p == 0;   /* p and d are parameters */
free(*a);  if (c) { } else { *a = 0; }  return *a == 0;             /* also when a call sets *a */
```

**What it costs in everyday code.** The usual C pattern is not affected, because this fix changes nothing for it:

```c
if (err) { free(p); }
...
if (!err) { use(p); }
```

| How it is proved | Today | With row 377 | With this fix |
|---|---|---|---|
| The two arms of the first `if` rejoin, with a resource saying who owns `p` | refused | refused | refused |
| The proof splits on `err` and proves each case to the end | verifies | verifies | verifies |
| `if (err) { free(p); return -1; } use(p);` | verifies | verifies | verifies |
| `if (err) { free(p); p = NULL; } if (p) { free(p); }`, split on `err` | verifies | verifies | verifies |

I tried the first row with `p` as a parameter and as a local, and with a read, a write, a comparison, a call and a
`free` as the later use. After the rejoin, Click takes the block as freed whatever `err` is.

What is newly refused is rarer: both arms free the block, and another pointer is stale on only one of them.

```c
if (k) { v = same(d); drop_at(&d); } else { v = 0; drop_at(&d); }
if (k) { u = 1; } else { u = v == 0; }     /* correct: v is stale only when k isn't 0 */
```

If the arms of the first `if` rejoin, Click accepts this today and refuses it with the fix. The way round is the same
split, and the C stays as it is. This verifies on all three:

```click
if k != 0 { step_until(function.exit); close(); }
else { step_until(function.exit); close(); }
```

**Checked against random programs.** 600 random joined `if`s, with a concrete run of each path deciding which are
correct:

| | Accepted today | With row 377 | With this fix |
|---|---|---|---|
| 300 false programs | 20 | 11 | 0 |
| 300 correct ones | 276 | 276 | 276 |

50 of the correct ones copy a freed pointer without using it.
The set has no program that tests the same condition twice, so it doesn't show that loss.

Lane 26 measured that loss on an earlier version of the fix (ec029762bb): of 1,338 correct random programs that verify
with row 377, 24 are refused (1.8%). All 24 are among the 631 that test one condition twice.

**What it costs in time.** A join visits only what its arms changed. Reading a pointer cell afterwards asks the
earlier joins about it only if that cell held a freed pointer at some time on a path. Measured in Click's work units:

| Joins in a row, and different cells read once after them | 8 | 32 | 128 |
|---|---|---|---|
| Making the joins | 703 | 2,863 | 11,503 |
| Reading the cells, none ever stale | 988 | 4,012 | 16,108 |
| Reading the cells, all of them once stale | 18,206 | 281,006 | not measured |

Here each join may change every cell. The last row is quadratic: about 273 units for each pair of a cell and a join. Each
answer is kept, so reading a cell again costs one lookup. An earlier version (d1bcd620eb) paid that for every cell.

**Still accepted after it, though false:**
- Row 414: a pointer copied in one arm, when the block is freed after the arms meet:
  `if (k) { v = p; } free(p); u = v == 0;`. It is accepted today too, and needs its own change.
- Row 377's limit: a pointer in a memory cell that a loop, not an `if`, leaves freed on some path.
- `d = keep(&t);` where `t` has ended and only the contract of `keep` says
that `d` is `&t`. It needs no join; it is row 297.

**C++ `try`/`catch`:** covered. Lane 26 tried six false programs on ec029762bb, and all are refused; master accepts all
six. Rust `match` doesn't apply, since the Rust that Click verifies has no freed pointers.

**Not known:** proofs can't rejoin after `&&` with `branch`, and I found no proof that rejoins after `?:`.
