# A called function pointer is read before or after its arguments

C11 6.5.2.2p10 leaves the two unsequenced: clang calls `one` and gcc calls `two`.

```c filename=order.c
static int one(int a) { return 1; }
static int two(int a) { return 2; }
int f(void) {
    int (*fp)(int) = one;
    int (*fq)(int) = two;
    return fp((fp = two) == fq);
}
```

```click
verifying "order.c";
int32 f() { ensures result == 2; }
```

```expect
fail: an assignment expression and an unsequenced read in a function designator or its arguments are not supported
```
