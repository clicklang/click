# A `static` definition of `memcpy` is refused

GCC 13 and Clang 18 at -O0 compile `x = y` as a call to `memcpy`, which here is
the file's own function that copies nothing: `f` returns 1.

```c filename=main.c
struct t { long a[2000]; };
static void *memcpy(void *a, const void *b, unsigned long n) { return a; }
struct t x, y;
int f(void) {
    x.a[0] = 1;
    y.a[0] = 2;
    memcpy(0, 0, 0);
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
fail: `static` definition of `memcpy` is not supported
```
