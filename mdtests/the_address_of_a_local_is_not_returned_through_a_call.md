# The address of a local is not returned through a call

GCC compiles the `return` as null once it has inlined `id`, and Clang does not,
so `result == q` does not hold of what `g` returns.

```c filename=t.c
int *id(int *q) { return q; }

int *g(void) {
    int x = 1;
    return id(&x);
}
```

```click
verifying "t.c";

int32* id(int32* q) { ensures result == q; }

int32* g() { ensures result != 0; }
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
