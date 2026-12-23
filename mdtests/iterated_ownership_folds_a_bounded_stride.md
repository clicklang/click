# Whole-clause `fold` accepts a stride whose index range is bounded

Each index owns two cells. `capacity < 1000` keeps every scaled index in
`int32`, so whole-clause `fold` can form the clause from
`data[0..capacity * 2]`. The refused case is
`mdtests/iterated_ownership_rejects_a_stride_that_leaves_int32.md`.

```c filename=iterated_ownership_folds_a_bounded_stride.c
void touch(int* data, int* occ, int capacity) {
    int t;
    t = 7;
    data[0] = t;
}
```

```click
resource pairs(data: int32*, occ: int32*, capacity: int32) {
    owns occ[0..capacity];
    forall (k: int32) where 0 <= k and k < capacity {
        if occ[k] == 0 {
            owns data[2 * k..2 * k + 2];
        }
    }
}
verifying "iterated_ownership_folds_a_bounded_stride.c";
void touch(int32* data, int32* occ, int32 capacity) {
    requires 0 < capacity;
    requires capacity < 1000;
    requires occ[0] == 0;
    owns occ[0..capacity];
    owns data[0..capacity * 2];
    requires forall (k: int32) { 0 <= k and k < capacity implies occ[k] == 0 };
} by {
    step();
    step();
    fold(pairs(data, occ, capacity)[..]);
    unfold(pairs(data, occ, capacity)[..]);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
