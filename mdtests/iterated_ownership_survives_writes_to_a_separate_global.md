# Writes to a separately owned global keep the iterated fact

The guard cells are named through a parameter, which could point into any
global. The context owns `H[0..1]` beside them, so neither the store nor the
call can change which elements the open fact claims. The refused case, where
the global is the guard array, is
`mdtests/iterated_ownership_is_dropped_by_a_call_that_writes_its_guards_as_a_global.md`.

```c filename=iterated_ownership_survives_writes_to_a_separate_global.c
int H[1];
void clear(void) { H[0] = 0; }
void f(int* data, int* occ) {
    H[0] = 1;
    clear();
    data[0] = 7;
}
```

```click
resource cells(data: int32*, occ: int32*) {
    owns occ[0..4];
    forall (k: int32) where 0 <= k and k < 4 {
        if occ[k] == 0 { owns data[k..k + 1]; }
    }
}
verifying "iterated_ownership_survives_writes_to_a_separate_global.c";
void clear() { owns H[0..1]; }
void f(int32* data, int32* occ) {
    owns cells(data, occ);
    owns H[0..1];
    requires occ[0] == 0;
} by {
    unfold(cells(data, occ));
    step();
    step();
    unfold(cells(data, occ)[0]);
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
