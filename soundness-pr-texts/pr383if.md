# Refuse a freed pointer that a comparison found equal

This closes part of a hole where a freed pointer stays usable. **It doesn't
close the hole; the forms still accepted are listed below.**

```c
int f(int *p, int *q) {
    if (q == p) {
        free(p);
        return q == 0;   /* use of a freed pointer: master accepts it */
    }
    ...
```

## Cause

A C comparison proves only that two addresses are the same number. The lookup
for freed pointers asked for pointers known to be the same pointer, so it missed
`q`.

## Change

A free now also files the block under its numeric address. A pointer whose
address is known to equal that number is refused, unless

- its block is proven distinct from the freed one;
- pointer equality puts it in a live object: static storage, or an object the
  function owns or views part of (the rule #8053 added);
- it is known to be null, so the path can't happen.

## Still accepted, though false

- **The pointer is read again after the free from an array at a symbolic index
  or from a global**: `a[i]` or `g`. 8 of our 20 false test programs have this
  form. They need the change that follows a pointer back across a free, which is
  separate. The other 12 are refused.
- **The comparison is kept in a variable** and tested later, before or after the
  free: `int e = q == p; free(p); if (!e) return 0; return q == 0;`.
- **The comparison is a subtraction**: `if (q - p != 0)`.
- **The comparison is with a displaced pointer**, `if (q == p + 1)`, for a `q` the
  function doesn't hold.

## Design check

- Part: reading a pointer value (fast)
- Why this part: every use of a pointer already asks whether it was freed
- Fast: one more keyed lookup, the freed block by its numeric address. No new
  scaling test: the existing ones for this lookup cover growing numbers of frees
  and aliases
- Slow: not touched
- Fact-stable: facts only refuse the read; they never change its value
- Failure: "use of a pointer into a freed allocation"

## Tests

Four new mdtests: one refused program, and three correct ones that must keep
verifying.

On master eb3275631c:

- `scripts/check.sh` passes: 11,270 tests, then 5 more, including all mdtests
- Clippy passes
- the fact-stability audit finds nothing on the mdtests that use `free` or
  `realloc`. The raise-lower audit lists 8 facts there that come back in another
  form, as many as without this change
- after that run, one new mdtest was cut down to a shorter program; it was
  verified again on its own
- on the previous base: cJSON passes 33 of 33 with 0.001% more work, and an
  independent run of random programs lost none of 1,301 correct ones

The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
