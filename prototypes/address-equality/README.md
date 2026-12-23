# Which addresses may be equal: measured options

Measurements for the soundness hunt's findings 8, 34, 74 and 86. The branch now
holds option D as it would ship. This directory records how the options
compared and is not for merging. Commit `6a004f85` has all five options, chosen
by the environment variable `CLICK_ADDR`:

- **M**: `master`. Distinct blocks always have distinct addresses.
- **A**: block identity no longer decides integer (`uintptr_t`) comparisons.
- **B**: A, and `==` on pointers is decided by blocks only when both operands
  name storage the function can see: a live local, a global, its own `malloc`.
- **C**: A, and passing a freed pointer to a pointer parameter, or storing it,
  is refused as undefined behavior.
- **D**: `==`, on pointers or on their integer addresses, is decided by blocks
  only when both objects are live here (visible storage, or a byte the function
  holds in `owns` or `views`) and, for integers, neither is one past the end.

False claims are cases the option still accepts. True claims are cases it
still proves.

| | M | A | B | C | D |
| --- | --- | --- | --- | --- | --- |
| False, 8 (integer addresses), of 6 | 6 | 0 | 0 | 0 | 0 |
| False, 34 (parameter against a local or new block), of 6 | 5 | 3 | 0 | 3 | 0 |
| False, 74 (ended locals), of 6 | 5 | 5 | 0 | 5 | 0 |
| False, 86 (freed pointer against a new block), of 6 | 6 | 6 | 0 | 4 | 0 |
| False, 57 (bare block), of 1 | 1 | 1 | 1 | 1 | 1 |
| False, other spellings and routes, of 36 | 18 | 15 | 0 | 15 | 0 |
| True, two visible live objects, of 3 | 3 | 3 | 3 | 3 | 3 |
| True, integer addresses of two live objects, of 2 | 2 | 0 | 0 | 0 | 2 |
| True, parameter or field with `owns` or `views`, of 7 | 7 | 7 | 0 | 7 | 7 |
| True only because of what callers pass, of 3 | 3 | 3 | 0 | 3 | 0 |
| True, moving a freed pointer without using it, of 4 | 4 | 4 | 4 | 2 | 4 |

`cases.py` and `routes.py` hold every case; `run.py` repeats the table with that commit's
binary.

## Option D as written

A program's `==` always lowers to the undecided address equality. When the two
blocks are distinct and both objects are live, the comparison also adds the fact
that the addresses differ. No fact changes the condition. An object is live when
it is a function, a global, or a local or allocation that has not ended, or when
the held resources allow reading a byte at the pointer. That last question is
the indexed one a load asks. Integer addresses must also be known to lie inside
their objects.

It gives the same verdict as the prototype's D on every case in the table.
`ship_cases.py` holds the later cases. Still accepted there, by other rules:

- 35: pointer offsets are exact in some rules and modulo 2^64 in others, and a
  pointer with any offset into an object is taken to be non-null.
- 51: `defined(q - p)` does not bound the distance.
- 130: a pointer to an ended local is taken to be non-null.
- 136: GCC answers `p == q` and `(uintptr_t)p == (uintptr_t)q` differently for
  one past the end of an adjacent object. Undecided is as far as D goes.
