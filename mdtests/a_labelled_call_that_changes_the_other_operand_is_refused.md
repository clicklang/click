# A labelled call that changes the other operand is refused

C may read the left `x` between `bump` and `back`, which gives 3.

```c filename=order.c
static int x = 1;
static int bump(void) { x = 2; return 1; }
static int back(void) { x = 1; return 1; }
int f(void) {
    x = 1;
    return x + ({ int k = 0; again: bump(); back(); k = 1; k; });
}
```

```click
verifying "order.c";
int32 f() {
    owns x;
    ensures result == 2;
}
```

```expect
fail: requires an explicit prerequisite proof
```
