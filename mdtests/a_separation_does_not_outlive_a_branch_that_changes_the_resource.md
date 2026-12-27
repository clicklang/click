# A separation does not outlive a branch that changes the resource

One arm lengthens `vec(n, d)` and the other keeps it folded. After they join,
the resource may be either, and `slot` may be `&d[1]`.

```c filename=a_separation_does_not_outlive_a_branch_that_changes_the_resource.c
int f(int *n, int *d, int *slot, int *r, int c) {
    if (c) { *n = 2; } else { *r = 2; }
    return 1;
}
```

```click
import click::separation;
verifying "a_separation_does_not_outlive_a_branch_that_changes_the_resource.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot, int32* r, int32 c) {
    owns vec(n, d);
    owns *r;
    consumes d[1..2];
    requires *n == 1;
    requires separate(vec(n, d), memory(*slot));
} by {
    branch ensuring { owns vec(n, d); } {
        true => { unfold(vec(n, d)); step(); fold(vec(n, d)); }
        false => { step(); }
    }
    have separate(vec(n, d), memory(*slot)) by close();
    step();
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(slot[0..1]))`
```
