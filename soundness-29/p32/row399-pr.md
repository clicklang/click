# Refuse a pointer a stored or displaced comparison found equal to a freed one

Follow-up to #8055, which refused a freed pointer that `if (q == p)` found equal to `p`. Two forms
were still accepted:

```c
int same = q == p;               /* the result kept in a variable */
free(p);
if (same) return q == 0;

if (q == p + 1) {                /* the end of the freed block */
    free(p);
    return q == 0;
}
```

`f(p, p)` and `f(p, p + 1)` make both use a freed pointer.

## Change

- Testing a stored address comparison files the equality it established, as `if (q == p)` does. This
  covers `!=`, `!`, and comparison of the variable with 0 or 1.
- The freed-pointer check also asks about the displaced spelling, such as `p + 1`, that the equality
  graph keeps for a pointer's numeric address.

46 source lines added.

## A program that is refused now

A `q` found equal to the end of `*p` is refused after `free(p)` unless something shows which object
it points to. It could be a live neighbour, and then the program is correct. Holding or viewing `*q`,
or `q` being a static object, is enough to keep it usable. This is the rule #8053 set for a pointer
to a freed block's end.

Returning or storing such a pointer stays accepted: Click counts that as moving it, not using it.

## Still accepted, though false

- The pointer is read again after the free from an array at a symbolic index or from a global.
- The comparison is a subtraction: `if (q - p != 0)`.

## Design check

- Part: assuming a condition, and the freed-pointer check (fast)
- Why this part: every branch assumes its condition, and every pointer use asks whether it was freed
- Fast: the condition's own top nodes are read, with no lookup; the check adds one lookup by numeric
  address class. 64 rounds of a store and a read after a free cost 70,053 units against 69,733
- Slow: not touched
- Fact-stable: the filed equality is a side fact, and the check only refuses
- Failure: "use of a pointer into a freed allocation"

## Tests

Three mdtests: two refused programs, and a correct one that must keep verifying.

On master 1c95464bd5:

- `scripts/check.sh` passes: 11,291 tests, then 5 more, including all mdtests.
- Clippy passes.
- Audits on the mdtests that use `free` or `realloc`: fact-stability finds nothing in 52,125 checks.
  Raise-lower lists 8 facts that come back in another form, as many as before.
- Not run: the nightly suite and cJSON.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
