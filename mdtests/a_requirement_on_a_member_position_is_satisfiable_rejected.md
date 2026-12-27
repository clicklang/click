# A requirement on a member's displaced address keeps its callers' states

The requirement holds of `f(&gs.b, 0)`, so it proves nothing false.

```c filename=run.c
struct i2 { int a; int b; }; struct i2 gs;
int f(int *y, int i) { gs.a = 5; gs.b = 6; return *y; }
int top(void) { return f(&gs.b, 0); }
```

```click
verifying "run.c";

int32 f(int32* y, int32 i) {
    owns gs;
    requires i == 0;
    requires y + i == &gs.b + i;
    ensures 0 == 1;
}

int32 top() { owns gs; ensures 0 == 1; }
```

```expect
fail: ensures 0 == 1
```
