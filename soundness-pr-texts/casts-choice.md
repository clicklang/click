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

- Cost: it refuses 1 of 2,122 correct test programs with casts and 0 of 2,528
  without, on a trial build. No repo file changes result (run without the
  resources part, which only accepts more).
- The resources part matters: without it, 75 of the 2,122 are refused. Rewriting
  those with other correct resources gives nearly the same result: null or owned
  by `if` or `match`, 74 of 75 accepted; always owned, 71 of 72; nested, 53 of 54.
- It isn't fooled by resources that only look right: 29 wrong definitions, two
  programs each, none accepted.
- Size of the resources part: about 220 lines, computed once when resources are
  defined, no search while checking a proof.
- Two resources with one name aren't confused. Each file uses its own
  definitions: in a folder with a sound and a wrong one, the wrong one is
  refused in both orders, and so it is when many programs run together.
  Importing two modules that share a name is already an error.
- Still accepted, and documented: the cast happens inside a called function; the
  integer goes through a call that returns it; it is made or
  reassigned in a loop and compared after it, with no invariant about it; it is kept in memory across a call.

**Choice B: change nothing and document the hole.** No correct program is
refused. The docs would say that Click does not check casts of pointers that may
be stale.

A stricter rule, refusing the cast itself, also closes the three call, loop and
memory forms, but it refuses 458 of 1,535 correct programs.

**Recommendation: A.** It catches the form people would write by hand and refuses
almost no correct code. It narrows the hole and does not close it.
