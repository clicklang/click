# A pointer a call leaves in produced memory is read after the call

`mk` stores the address of `x` in the cell it hands back, so the store
through `*o` changes `x`, and `f` returns 2. Read in an earlier state, the
cell could not hold a local's address, and `x` would seem to stay 1.

```c filename=make_cell.c
void mk(int **o, int *p);

int f(int **o) {
    int x = 1;
    mk(o, &x);
    **o = 2;
    return x;
}
```

```click
verifying "make_cell.c";

extern void mk(int32** o, int32* p) {
    produces o[0..1];
    ensures *o == p;
}

int32 f(int32** o) {
    produces o[0..1];
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 2, right side evaluated to 1
```
