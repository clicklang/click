# A separation does not outlive a change of a quantity

`vec(n, d)` covers nothing while `*n` is 0 and `*d` once `*n` is 1.

```c filename=a_separation_does_not_outlive_a_change_of_a_quantity.c
int f(int *n, int *d, int *slot) { *n = 1; return 1; }
```

```click
import click::separation;
verifying "a_separation_does_not_outlive_a_change_of_a_quantity.c";
resource cell(d: int32*) { owns *d; }
resource vec(n: int32*, d: int32*) { owns *n; owns *n of cell(d); }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes cell(d);
    requires *n == 0;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    unfold(vec(n, d));
    step();
    fold(vec(n, d));
    have separate(vec(n, d), memory(*slot)) by close();
    step();
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(slot[0..1]))`
```
