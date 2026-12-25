# A pointer to a called function's local is dead after the call

`f` declares nothing before the call, so the callee's local takes the plain
block of its name. The block still ends with the call: at `-O2`, GCC returns 0
here and Clang returns an arbitrary value.

```c filename=callee_local.c
static int *g(void) {
    int v = 3;
    int *p = &v;
    return p;
}

int f(void) { return *g(); }
```

```click
verifying "callee_local.c";

int f() { ensures result == 3; }
```

```expect
fail: invalid memory access
```
