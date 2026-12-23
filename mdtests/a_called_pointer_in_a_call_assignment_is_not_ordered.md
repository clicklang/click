# A call assigned directly to a local has the same unordered pointer

The assignment form is parsed separately from other calls. clang returns 1 and
gcc returns 2.

```c filename=order.c
static int one(int a) { return 1; }
static int two(int a) { return 2; }
int f(void) {
    int (*fp)(int) = one;
    int (*fq)(int) = two;
    int r;
    r = fp((fp = two) == fq);
    return r;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 2; }
```

```expect
fail: an assignment expression and an unsequenced read in a function designator or its arguments are not supported
```
