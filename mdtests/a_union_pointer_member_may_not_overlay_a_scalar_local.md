# A `long` local may not be written as a pointer to a union

C11 6.5p7 makes the store undefined.

```c filename=order.c
union u { int a; };
struct s { union u *a; };
int f(void) {
    long x = 0;
    struct s *p = (struct s *)(void *)&x;
    p->a = 0;
    return x == 0;
}
```

```click
verifying "order.c";
int32 f() { ensures result == 1; }
```

```expect
fail: an object of type `long` accessed through an lvalue of type `struct s`
```
