# A call that writes separately owned memory keeps the iterated fact

The caller owns `other[0..1]` beside the guard cells, so `clear(other)` cannot
change which elements the open iterated fact claims. The refused case, where
the call writes a guard cell, is
`mdtests/iterated_ownership_is_dropped_by_a_call_that_writes_its_guards.md`.

```c filename=iterated_ownership_survives_a_call_beside_its_guards.c
void clear(int* cell) { cell[0] = 0; }
void f(int* data, int* occ, int* other) {
    clear(other);
    data[0] = 7;
}
```

```click
resource cells(data: int32*, occ: int32*) {
    owns occ[0..4];
    forall (k: int32) where 0 <= k and k < 4 {
        if occ[k] == 0 {
            owns data[k..k + 1];
        }
    }
}

verifying "iterated_ownership_survives_a_call_beside_its_guards.c";

void clear(int32* cell) {
    owns cell[0..1];
    ensures cell[0] == 0;
}

void f(int32* data, int32* occ, int32* other) {
    owns cells(data, occ);
    owns other[0..1];
    requires occ[0] == 0;
} by {
    unfold(cells(data, occ));
    unfold(cells(data, occ)[0]);
    step();
    step_until(function.exit);
    have occ[0] == 0;
    fold(cells(data, occ)[0]);
    fold(cells(data, occ));
    close();
}
```

```expect
pass
```
