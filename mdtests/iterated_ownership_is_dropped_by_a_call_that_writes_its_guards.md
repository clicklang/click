# A call that writes a guard cell drops the iterated fact

While `cells` is open, `clear(occ)` changes `occ[0]` from 1 to 0. The iterated
fact held no element at index 0 before the call, so reading its guard again
afterwards must not hand out `data[0]`. If the fact outlived the call, `f` would
write the caller's `data[0]`, which its contract never mentions, and `g` would
verify although it returns 7. A call that misses the guard cells keeps the
fact: `mdtests/iterated_ownership_survives_a_call_beside_its_guards.md`.

```c filename=iterated_ownership_is_dropped_by_a_call_that_writes_its_guards.c
void clear(int* occ) { occ[0] = 0; }
void f(int* data, int* occ) {
    clear(occ);
    data[0] = 7;
}
int g(int* data, int* occ) {
    data[0] = 1;
    f(data, occ);
    return data[0];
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

verifying "iterated_ownership_is_dropped_by_a_call_that_writes_its_guards.c";

void clear(int32* occ) {
    owns occ[0..1];
    ensures occ[0] == 0;
}

void f(int32* data, int32* occ) {
    owns cells(data, occ);
    requires occ[0] == 1;
} by {
    unfold(cells(data, occ));
    step();
    unfold(cells(data, occ)[0]);
    step_until(function.exit);
    have occ[0] == 0;
    fold(cells(data, occ)[0]);
    fold(cells(data, occ));
    close();
}

int32 g(int32* data, int32* occ) {
    owns cells(data, occ);
    owns data[0..1];
    requires occ[0] == 1;
    ensures result == 1;
}
```

```expect
fail: the selected iterated ownership fact is not held
```
