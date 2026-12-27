# Pointers cast to integers: narrow the hole, or document it

**The hole.** #8079 made Click refuse `q == n` when `n` is a new block and `q`
may be a pointer kept from a freed one. Casting both pointers to `uintptr_t`
first gets round it:

```c
free(p);
int *n = malloc(4);
return (uintptr_t)q == (uintptr_t)n;   /* q may be p */
```

If `q` is `p`, using it after the `free` is undefined behavior, and Click does
not ask you to rule that out.

**Choice A: refuse the direct forms.** Click refuses to compare or combine the
two integers unless `q` is shown live or null. A held resource counts if its
body shows that `q` is live or null.

- Cost: no repo file changes result, on a trial build without the part about
  resources. That build refuses 75 of 2,122 correct test programs with casts and
  0 of 2,528 without. In 74 of the 75 a resource says that `h` is null or owned
  (`if h != 0 { owns h[0..1]; }`), so the resources part should bring them back.
  It is not built.
- Size of the resources part: about 90 lines, computed once when resources are
  defined, no search while checking a proof.
- Still accepted, and documented: the cast happens inside a called function; the
  integer goes through a call that returns it; a loop reassigns it with no
  invariant about it; it is kept in memory across a call.

**Choice B: change nothing and document the hole.** No correct program is
refused. The docs would say that Click does not check casts of pointers that may
be stale.

A stricter rule, refusing the cast itself, also closes the three call, loop and
memory forms, but it refuses 458 of 1,535 correct programs.

**Recommendation: A**, once the resources part is built and counted. It catches the form people would write by hand. It narrows the hole and does not
close it.
