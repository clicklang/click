# A store to a global uses the owner an unfold returned

The control for `a_store_to_a_global_needs_its_folded_owner.md`: the resource is
unfolded before the store.

```c filename=a_store_to_a_global_uses_an_unfolded_owner.c
int g;
int use(void) { g = 0; g = 7; return 0; }
```

```click
verifying "a_store_to_a_global_uses_an_unfolded_owner.c";

resource cell(p: int32*) { owns *p; fact *p == 0; }

int32 use() { owns g; ensures g == 7; } by {
    step(); fold(cell(&g)); unfold(cell(&g)); step(); step_until(function.exit); close();
}
```

```expect
pass
```
