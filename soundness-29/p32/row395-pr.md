# Refuse a pointer to the end of a freed block

```c
extern int *id(int *x);          /* ensures result == x */
int f(int *p) {
    int *s = id(p + 1);
    free(p);
    return s == 0;               /* use of a freed pointer: master accepts it */
}
```

`s` points one past the end of the block at `p`, so its value is indeterminate
after the free, just like `p`. gcc and clang use that: we have a full program
where Click proves 7 and both return 1 at `-O2`.

## Cause

A pointer known to equal a freed block's start or one of its elements was
already refused. One equal to its end wasn't, because a live neighbour can start
at that address.

## Change

The end now counts as a place in the freed block. A pointer to that address
stays usable if it is known to be in a live object:

- static storage, such as a global array;
- an object the function owns or views part of, or one past its end.

Pointer equality must prove which object it is. A comparison that found equal
addresses doesn't count.

**When both are at one address:** with `q == p + 1` and `q` held, `id(q)` stays
usable and `id(p + 1)` is refused. The contract says which of the two pointers
came back, and that decides it.

## Still accepted, though false

- a pointer the function doesn't hold, known to be at the end only as a number:
  by a C test, `if (q == p + 1) { free(p); return q == 0; }`, or by
  `requires (q as uint64) == ((p + 1) as uint64)`;
- a contract that names two places: `ensures result == x or result == a + 4`.

## Design check

- Part: reading a pointer value (fast)
- Why this part: every use of a pointer already asks whether it was freed
- Fast: the pointer's storage block and place among the passed pointers, by its
  equality class; the held object, by its object key. Asked only once a freed
  block matches. Scaling test:
  `a_live_object_query_ignores_the_aliases_and_the_other_held_objects`, sizes
  16, 64 and 256
- Slow: not touched
- Fact-stable: facts only refuse the read; they never change its value
- Failure: "use of a pointer into a freed allocation"

## Tests

Two new mdtests: the program above, and a live array that starts where the freed
block ends.

- `scripts/check.sh` passes: 11,258 tests, then 5 more, including all mdtests
- Clippy passes
- the fact-stability audit finds nothing on the mdtests that use `free` or
  `realloc`. The raise-lower audit lists 8 facts there that come back in another
  form; a build without this change lists 8 on the same programs
- those ran before the docs edit in this commit; `scripts/check.sh --docs-only`
  passes with it

The nightly suite was not run. A separate set of 46 false programs has 4 still
accepted, all of the first form above. No correct program in that set, or of
1,301 random ones, is lost.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
