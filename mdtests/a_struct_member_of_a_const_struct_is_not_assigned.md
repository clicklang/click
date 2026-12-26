# A struct member of a const struct is not assigned

A member held by value is part of the constant struct.

```c filename=assign.c
struct r { int a; int b; };
struct h { int n; struct r v; };

void f(const struct h *h, const struct r *s) {
    h->v = *s;
}
```

```click
verifying "assign.c";
```

```expect
fail: cannot modify a const-qualified lvalue
```
