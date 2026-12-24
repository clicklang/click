# A `long` local may not be written as a function pointer

C11 6.5p7 makes the store undefined. An object pointer or integer member is
already refused the same way.

```c filename=order.c
struct ops { int (*fn)(int); };
static int id(int a) { return a; }
int f(void) {
    long x = 0;
    struct ops *p = (struct ops *)(void *)&x;
    p->fn = id;
    return p->fn(3);
}
```

```click
verifying "order.c";
int32 f() { ensures result == 3; }
```

```expect
fail: an object of type `long` accessed through an lvalue of type `struct ops`
```
