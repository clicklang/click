## What was accepted

```c
int f(void) { int x = 1; x = x++; return x; }
int g(void) { int i = 0; int a[2] = { i++, i++ }; return a[0]; }
```

Click proved `f` returns 1 and `g` returns 0. C promises neither result: `x = x++` is undefined (C11 6.5p2), and the elements of an initializer list have no fixed order (C11 6.7.9p23). No compiler was seen to contradict what Click proved.

## Fix

- **Assignments:** an assignment and another update of its target, with no sequence point between them, are refused. This covers `x = ++x + 1`, `i = 1 && i++` and `a = a = 3`. Calls, `&&`, `||`, `?:` and statement expressions count as sequence points where C says so, so `i = id(i++)` and `i = i++ && 1` still verify.
- **Stores through a pointer:** if the updated variable is a global or has its address taken, the proof must show that it is separate from the stored object. `a[g++] = 4` verifies; `*p = x++` with `p == &x` does not.
- **Automatic array initializers:** refused when one element's update, or its call, may change a value another element reads or updates. `{ id(1), id(2) }`, `{ i++, j++ }` and `{ i++, id(3) }` still verify.
- `RESOURCE_SEMANTICS_VERSION` is now 108.

## Limits

- `{ id(1), g }` with a global `g` is now refused, even if `id` leaves `g` alone.
- Several calls in one initializer list, or a call and a statement expression, are checked in left-to-right order only. `{ next(), next() }` still verifies in that order, which C does not promise. The C reference says so.

## Checked

- `scripts/check.sh`: exit 0, 10,977 tests, all mdtests and examples. No checked-in C had to change.
- 96 small programs. Of the 52 that are undefined or depend on the order, 32 verified before (on a build of master from December 23) and 3 do now; those 3 are the initializer calls described above. Of the 44 correct ones, 32 verified before and 31 do now; the lost one is `{ id(1), g }`.
- Eight new mdtests, and two new scaling tests: work grows linearly with the length of an initializer list and with the number of statements.
- Clippy passes on `click-program`. Over all targets it stops at `src/scaling_tests/kernel/tests/execution_tests.rs:662`, which is the same on master.

## Not run

The nightly suite, and the scaling tests outside the C front end.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
