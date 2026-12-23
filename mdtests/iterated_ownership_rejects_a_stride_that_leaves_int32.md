# Whole-clause `fold` refuses a stride that carries an index out of `int32`

Each index owns `data[1073741824 * k..1073741824 * k + 1073741824]`, so the
four elements cover `data[0..4294967296]`. At `int32` that upper bound wraps to
zero, and the covering range looks empty. Forming the clause from it would own
`data[0]` without consuming it: `f` would write the caller's `d[0]`, which its
contract never mentions, while `g` still claimed to return 1. Compiled and
run, `g` returns 7. The accepted case with a bounded index is
`mdtests/iterated_ownership_folds_a_bounded_stride.md`.

```c filename=iterated_ownership_rejects_a_stride_that_leaves_int32.c
void f(int* data, int* occ) {
    int t;
    t = 7;
    data[0] = t;
}
int g(int* occ, int* d) {
    d[0] = 1;
    f(d, occ);
    return d[0];
}
```

```click
resource cells(data: int32*, occ: int32*) {
    owns occ[0..4];
    forall (k: int32) where 0 <= k and k < 4 {
        if occ[k] == 0 {
            owns data[1073741824 * k..1073741824 * k + 1073741824];
        }
    }
}

verifying "iterated_ownership_rejects_a_stride_that_leaves_int32.c";

void f(int32* data, int32* occ) {
    owns occ[0..4];
    requires occ[0] == 0;
    requires forall (k: int32) { 0 <= k and k < 4 implies occ[k] == 0 };
} by {
    step();
    step();
    fold(cells(data, occ)[..]);
    unfold(cells(data, occ)[0]);
    step_until(function.exit);
    close();
}

int32 g(int32* occ, int32* d) {
    owns occ[0..4];
    owns d[0..1];
    requires occ[0] == 0;
    requires forall (k: int32) { 0 <= k and k < 4 implies occ[k] == 0 };
    ensures result == 1;
}
```

```expect
fail: may not fit in `int32`
```
