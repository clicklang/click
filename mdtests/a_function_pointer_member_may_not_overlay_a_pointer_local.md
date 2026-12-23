# An `int *` local may not be written as a function pointer

C11 6.5p7 makes the store undefined, here through a struct nested in another.

```c filename=order.c
struct ops { int (*fn)(int); };
struct holder { struct ops ops; };
int f(void) {
    int *x = 0;
    struct holder *p = (struct holder *)(void *)&x;
    p->ops.fn = 0;
    return x == 0;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 1; }
```

```expect
fail: an object of type `int *` accessed through an lvalue of type `struct ops`
```
