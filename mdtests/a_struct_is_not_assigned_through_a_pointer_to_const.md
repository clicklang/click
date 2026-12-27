# A struct is not assigned through a pointer to const

The struct `s` points to is constant.

```c filename=assign.c
struct r { int a; int b; };

void f(const struct r *s, struct r *p) {
    *s = *p;
}
```

```click
verifying "assign.c";
```

```expect
fail: cannot modify a const-qualified lvalue
```
