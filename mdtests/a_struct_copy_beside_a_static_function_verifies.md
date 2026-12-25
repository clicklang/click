# A struct copy beside a `static` function with its own name

The control for `a_static_memcpy_is_refused.md`: under another name the function
is never called for `x = y`, and `f` returns 2.

```c filename=main.c
struct t { long a[2000]; };
static void *my_memcpy(void *a, const void *b, unsigned long n) { return a; }
struct t x, y;
int f(void) {
    x.a[0] = 1;
    y.a[0] = 2;
    my_memcpy(0, 0, 0);
    x = y;
    return x.a[0];
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "main.c";

int32 f() {
    owns x;
    owns y;
    ensures result == 2;
}
```

```expect
pass
```
