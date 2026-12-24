# A call that writes a guard cell under another name drops the iterated fact

The clause names its guard cells through the parameter `occ`, and `clear()`
writes them as the global `G`. The contract says `occ == &G[0]`, so the call
changes `occ[0]` from 1 to 0 although the two names share no spelling. If the
fact outlived the call, `f` would write the caller's `D[0]` and `g` would
verify although it returns 7. The accepted case, where the global is separate
from the guard cells, is
`mdtests/iterated_ownership_survives_writes_to_a_separate_global.md`.

```c filename=iterated_ownership_is_dropped_by_a_call_that_writes_its_guards_as_a_global.c
int G[4];
int D[4];
void clear(void) { G[0] = 0; }
void f(int* occ) {
    clear();
    D[0] = 7;
}
int g(int* occ) {
    D[0] = 1;
    f(occ);
    return D[0];
}
```

```click
resource cells(data: int32*, occ: int32*) {
    owns occ[0..4];
    forall (k: int32) where 0 <= k and k < 4 {
        if occ[k] == 0 { owns data[k..k + 1]; }
    }
}
verifying "iterated_ownership_is_dropped_by_a_call_that_writes_its_guards_as_a_global.c";

void clear() { owns G[0..1]; ensures G[0] == 0; }
void f(int32* occ) {
    owns cells(&D[0], occ);
    requires occ == &G[0];
    requires occ[0] == 1;
} by {
    unfold(cells(&D[0], occ));
    step();
    have occ[0] == 0;
    unfold(cells(&D[0], occ)[0]);
    step();
    have occ[0] == 0;
    fold(cells(&D[0], occ)[0]);
    fold(cells(&D[0], occ));
    step_until(function.exit);
    close();
}
int32 g(int32* occ) {
    owns cells(&D[0], occ);
    owns D[0..1];
    requires occ == &G[0];
    requires occ[0] == 1;
    ensures result == 1;
}
```

```expect
fail: the selected iterated ownership fact is not held
```
