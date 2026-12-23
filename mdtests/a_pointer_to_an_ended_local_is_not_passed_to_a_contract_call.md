# A pointer to an ended local is not passed to a function applied by contract

`nonnull` was proved for a pointer that has a value. The pointer from `g` has
none, so the contract says nothing about it: GCC compiles `return &v;` as null
and `f` returns 0.

```c filename=ended_local_contract_call.c
static int *g(void) {
    int v = 3;
    return &v;
}

int nonnull(int *p) { return p != 0; }

int f(void) { return nonnull(g()); }
```

```click
verifying "ended_local_contract_call.c";

int nonnull(int *p) {
    ensures p != 0 implies result == 1;
    ensures p == 0 implies result == 0;
}

int f() { ensures result == 1; }
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
