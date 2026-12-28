# The returned address of a local is not its escaped address

GCC returns null for `return &v;` but stores the real address through `out`,
so the two differ there. Clang makes them equal.

```c filename=t.c
int *g(int **out) {
    int v = 3;
    *out = &v;
    return &v;
}
```

```click
verifying "t.c";

int32* g(int32** out) {
    owns out[0..1];
    ensures result == *out;
}
```

```expect
fail: unclosed goal
```
