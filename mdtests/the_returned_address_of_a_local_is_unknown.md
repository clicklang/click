# The returned address of a local is unknown

The local ends with the call, so its address has no value (C11 6.2.4p2). GCC
compiles `return &x;` as null and `f` returns 0 there; Clang returns 1.

```c filename=t.c
int *g(void) {
    int x = 1;
    return &x;
}

int f(void) {
    int *p = g();
    return p != 0;
}
```

```click
verifying "t.c";

int32* g() { ensures result != 0; }

int32 f() { ensures result == 1; }
```

```expect
fail: `ensures result != 0` failed
```
