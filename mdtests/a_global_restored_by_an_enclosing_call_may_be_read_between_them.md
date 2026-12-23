# A global restored by an enclosing call may be read between them

C may read the left `x` after `bump` returns its argument and before `back` runs.

```c filename=order.c
static int x = 1;
static int bump(void) { x = 2; return 1; }
static int back(int a) { x = 1; return a; }
int f(void) { x = 1; return x + back(bump()); }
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
