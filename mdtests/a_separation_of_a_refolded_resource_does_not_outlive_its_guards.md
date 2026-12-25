# A separation of a resource does not outlive a change of its guards

Storing 0 to `occ[1]` adds `d[1]` to what `cells(occ, d)` covers, so the
precondition's separation proves nothing about the resource folded after the
store.

```c filename=a_separation_of_a_refolded_resource_does_not_outlive_its_guards.c
int f(int *occ, int *d, int *slot) { occ[1] = 0; return 1; }
```

```click
import click::separation;
verifying "a_separation_of_a_refolded_resource_does_not_outlive_its_guards.c";
resource cells(occ: int32*, d: int32*) { owns occ[0..2]; forall (k: int32) where 0 <= k and k < 2 { if occ[k] == 0 { owns d[k..k + 1]; } } }
int32 f(int32* occ, int32* d, int32* slot) {
    owns cells(occ, d);
    consumes d[1..2];
    requires occ[1] == 1;
    requires separate(cells(occ, d), memory(*slot));
    ensures separate(cells(occ, d), memory(*slot));
} by {
    unfold(cells(occ, d));
    step();
    fold(cells(occ, d)[1]);
    fold(cells(occ, d));
    have separate(cells(occ, d), memory(*slot)) by close();
    step();
    close();
}
```

```expect
fail: could not establish `separate(cells(occ, d), memory(slot[0..1]))`
```
