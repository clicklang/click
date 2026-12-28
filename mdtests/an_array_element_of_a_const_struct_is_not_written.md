# An array element of a const struct is not written

The elements of an array member are part of the constant struct.

```c filename=assign.c
struct h { int n; int a[2]; };

void f(const struct h *h) {
    h->a[1] = 1;
}
```

```click
verifying "assign.c";
```

```expect
fail: cannot modify a const-qualified lvalue
```
