# A store keeps a cell a folded resource owns

`vec(n, p)` is folded when `*r` is written. The caller owns `*r` separately, so
the store changes neither `*n` nor `p[0]`, and unfolding `vec(n, p)` gives back
the elements with their values.

```c filename=a_store_keeps_a_cell_a_folded_resource_owns.c
int32 f(int32* n, int32* p, int32* r) {
    p[0] = 3;
    *n = 3;
    *r = 9;
    return p[0];
}
```

```click
verifying "a_store_keeps_a_cell_a_folded_resource_owns.c";

resource vec(n: int32*, p: int32*) {
    owns *n;
    owns p[0..*n];
}

int32 f(int32* n, int32* p, int32* r) {
    owns *n;
    owns p[0..3];
    owns *r;
    ensures result == 3;
} by {
    step();
    step();
    fold(vec(n, p));
    step();
    unfold(vec(n, p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
