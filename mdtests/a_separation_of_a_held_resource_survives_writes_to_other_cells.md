# A separation of a held resource survives writes to other cells

`vec(n, d)` stays folded, and it owns `*n`, the only cell its extent is read
from. No store to `*r` or `i`, inside the loop or outside it, can change what it
covers, so the precondition's separation still speaks of it.

```c filename=a_separation_of_a_held_resource_survives_writes_to_other_cells.c
int f(int *n, int *d, int *slot, int *r) {
    int i = 0;
    *r = 5;
    while (i < 3) {
        *r = i;
        i = i + 1;
    }
    *r = 7;
    return 1;
}
```

```click
import click::separation;
verifying "a_separation_of_a_held_resource_survives_writes_to_other_cells.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot, int32* r) {
    owns vec(n, d);
    owns *r;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    step_until(statement(2).entry);
    have separate(vec(n, d), memory(*slot)) by close();
    loop {
        invariant 0 <= i;
        invariant i <= 3;
        decreases 3 - i;
        owns *r;
    }
    have separate(vec(n, d), memory(*slot)) by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
