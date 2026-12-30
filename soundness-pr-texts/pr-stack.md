# Accept 64-bit indices into member arrays, and members beside struct padding

These correct functions were refused:

```c
struct s { int len; int w[4]; long data[4]; };
struct t { int len; long data[4]; };
/* owns *s; requires i <= 4 */
int  g(struct s *s, unsigned long i) { int *p = s->w + i; return 0; }
/* views s->len; views s->data[0..4]; requires i < 4 */
long f(struct t *s, unsigned long i) { return s->data[i]; }
```

## Changes

1. **An index is bounded in its own type.** The bounds of `s->w + i` were asked for a 32-bit index. For a 64-bit or `unsigned` one the check now bounds the index itself, so that `i * size` cannot wrap.
2. **Padding ends with its clause.** In `struct t`, `views s->len` leaves the padding after `len` unwritten. An access at an index was placed only up to whole objects of that clause, so four bytes in every eight after them counted as padding. An access known to lie before the clause's objects, or past the last of them, meets none of it. The number of objects must be the clause's own constant and the index must have recorded bounds; otherwise the refusal stays.
3. **An overflow of known constants is decided at once.** With `i == 2^59`, whether `(int64)i * 16` overflows was left to the search, which spent over a million units refuting it. The check now looks each operand's constant up.

## One checked-in test changes

`mdtests/a_struct_array_index_does_not_wrap_into_bounds.md` stores to `a[2^61]` in an array of 8-byte structs:

```diff
-fail: requires proof excluding signed overflow
+fail: produced undefined behavior: signed overflow
```

The program is still refused, for the same overflow. Change 3 now decides that it happens, where the step used to ask for a proof that it doesn't. The new `a_struct_array_index_with_no_known_value_owes_that_it_does_not_wrap.md` keeps the case where the step still has to ask.

## Design check

- Part: checking of address bounds, reads and overflow (fast)
- Why this part: every step that forms or reads such an address asks these questions
- Fast: recorded bounds of each index in the address, keyed by the index; the constant of an operand's equality class, one lookup each. Scaling tests: `a_bounded_index_is_placed_beside_any_number_of_facts` (16, 256 objects, facts and bounds of the index) and `an_overflow_of_known_constants_costs_the_same_beside_any_facts` (16, 64, 256 equalities and names)
- Slow: not touched
- Fact-stable: they decide a check and change no term; the audit reports 0 failing
- Failure: unchanged, except the message above

## Checks

On `61614728c8`, merged with master 22e11f1e44: `scripts/check.sh` exit 0 (11,577 + 5 passed), Clippy exit 0, design sweep unchanged. Fact stability: 0 failing of 953,329. Raise-lower: 19 failing records, none added by this branch.

Twelve further programs write padding through a byte pointer and then read it back or read a wider value: the eight wrong ones are refused.

An independent attack by another session ran about 9,760 programs over this branch and the follow-up for `p = a + 1; p[i]`: no false claim accepted, no correct program lost, 144 more correct programs verified by this branch. Not run: nightly.

## Still refused

`m[j][i]` and `m[i][1]` with an `unsigned long i` on a local two-dimensional array, `s->c[i].w[3]` with a 64-bit `i`, and `s->tail == 5` after `s->w[i] = 1`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
