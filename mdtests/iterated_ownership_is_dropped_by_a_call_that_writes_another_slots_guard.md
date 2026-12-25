# An open slot does not excuse a call that writes another slot's guard

Index 0 is open, but `clear(occ)` changes `occ[1]` from 1 to 0. The fact held no
element at index 1 before the call. If it outlived the call, `f` could take the
caller's `data[1]`, and `g` would verify although it returns 7. The kept case is
`mdtests/iterated_ownership_survives_a_call_that_writes_an_open_slots_guard.md`.

```c filename=iterated_ownership_is_dropped_by_a_call_that_writes_another_slots_guard.c
void clear(int* occ) { occ[1] = 0; }
void f(int* data, int* occ) {
    clear(occ);
    data[1] = 7;
}
int g(int* data, int* occ) {
    data[1] = 1;
    f(data, occ);
    return data[1];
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

verifying "iterated_ownership_is_dropped_by_a_call_that_writes_another_slots_guard.c";

void clear(int32* occ) {
    owns occ[1..2];
    ensures occ[1] == 0;
}

void f(int32* data, int32* occ) {
    owns cells(data, occ);
    requires occ[0] == 0;
    requires occ[1] == 1;
} by {
    unfold(cells(data, occ));
    unfold(cells(data, occ)[0]);
    step();
    unfold(cells(data, occ)[1]);
    step_until(function.exit);
    fold(cells(data, occ)[1]);
    fold(cells(data, occ)[0]);
    fold(cells(data, occ));
    close();
}

int32 g(int32* data, int32* occ) {
    owns cells(data, occ);
    owns data[1..2];
    requires occ[0] == 0;
    requires occ[1] == 1;
    ensures result == 1;
}
```

```expect
fail: the selected iterated ownership fact is not held
```
