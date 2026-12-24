# A call that writes the guard of an open slot keeps the iterated fact

Index 0 is unfolded before `clear(occ)` writes `occ[0]`, so the iterated fact
claims nothing there and the call cannot change what it holds. The same goes
for a symbolic index. The refused cases, where the call may write a guard the
fact still reads, are
`mdtests/iterated_ownership_is_dropped_by_a_call_that_writes_another_slots_guard.md`
and `mdtests/iterated_ownership_is_dropped_by_a_call_that_writes_past_an_open_slot.md`.

```c filename=iterated_ownership_survives_a_call_that_writes_an_open_slots_guard.c
void clear(int* occ) { occ[0] = 0; }
void clear_at(int* occ, int i) { occ[i] = 0; }
void f(int* data, int* occ) {
    clear(occ);
    data[0] = 7;
}
void g(int* data, int* occ, int i) { clear_at(occ, i); }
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

verifying "iterated_ownership_survives_a_call_that_writes_an_open_slots_guard.c";

void clear(int32* occ) {
    owns occ[0..1];
    ensures occ[0] == 0;
}

void clear_at(int32* occ, int32 i) {
    requires 0 <= i and i < 4;
    owns occ[i..i + 1];
    ensures occ[i] == 0;
}

void f(int32* data, int32* occ) {
    owns cells(data, occ);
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

void g(int32* data, int32* occ, int32 i) {
    owns cells(data, occ);
    requires 0 <= i and i < 4;
    requires occ[i] == 0;
} by {
    unfold(cells(data, occ));
    unfold(cells(data, occ)[i]);
    step();
    step_until(function.exit);
    have occ[i] == 0;
    fold(cells(data, occ)[i]);
    fold(cells(data, occ));
    close();
}
```

```expect
pass
```
