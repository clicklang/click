# A call shows that a member's element is in its array

`go.m` has two elements, so `go.m[2].b` is outside it.

```c filename=run.c
struct i2 { int a; int b; };
struct outer { int x; struct i2 m[2]; int t[3]; };
struct outer go;
int f(int i) { int *y = &go.m[i].b; return 0; }
int top(void) { return f(2); }
```

```click
verifying "run.c";

int32 f(int32 i) { requires defined(&go.m[i].b); ensures result == 0; }

int32 top() { ensures result == 0; }
```

```expect
fail: precondition clause 1 of `f`
```
