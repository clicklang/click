# Which addresses may be equal: measured options

Prototype for the soundness hunt's findings 8, 34, 74 and 86. Not for merging.
The environment variable `CLICK_ADDR` selects the option in this build:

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

`cases.py` and `routes.py` hold every case; `run.py` repeats the table.

D's prototype is not the design to merge: it consults pointer-equality facts
while lowering `==`, which lowering must not do. The real change would always
lower to the undecided address equality and add "not equal" as a side fact when
both objects are live.
