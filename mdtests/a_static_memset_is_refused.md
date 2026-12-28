# A `static` definition of `memset` is refused

Clang 18 at -O0 compiles the initializer of `x` as a call to `memset`, which here
is the file's own function that clears nothing: `h` returns what the stack held.

```c filename=main.c
struct t { int a; int b[2000]; };
static void *memset(void *a, int c, unsigned long n) { return a; }
int h(void) {
    struct t x = {0};
    memset(0, 0, 0);
    return x.b[7] + x.a;
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "main.c";

int32 h() {
    ensures result == 0;
}
```

```expect
fail: `static` definition of `memset` is not supported
```
