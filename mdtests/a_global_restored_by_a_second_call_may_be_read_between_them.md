# A global restored by a second call may be read between them

C may read the left `x` after `bump` and before `back`, which gives 3. That `x` is
1 again once both have run is not enough.

```c filename=order.c
static int x = 1;
static int bump(void) { x = 2; return 1; }
static int back(void) { x = 1; return 1; }
int f(void) { x = 1; return x + (bump() && back()); }
```

```click
verifying "order.c";
int32 f() {
    owns x;
    ensures result == 2;
}
```

```expect
fail: read in the other operand, unchanged, so the read gives one value in either order
```
