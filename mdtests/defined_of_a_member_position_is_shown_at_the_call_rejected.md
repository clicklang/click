# A call shows a position in a member

`gs.a` has the positions 0 and 1, not 2.

```c filename=run.c
struct i2 { int a; int b; }; struct i2 gs;
int f(int i) { int *y = &gs.a + i; return 0; }
int top(void) { return f(2); }
```

```click
verifying "run.c";

int32 f(int32 i) { requires defined(&gs.a + i); ensures result == 0; }

int32 top() { ensures result == 0; }
```

```expect
fail: precondition clause 1 of `f`
```
