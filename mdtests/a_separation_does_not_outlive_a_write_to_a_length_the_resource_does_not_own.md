# A separation does not outlive a write to a length the resource does not own

`part(n, d)` only views `*n`, the cell its extent is read from, so the store changes
what the folded resource covers.

```c filename=a_separation_does_not_outlive_a_write_to_a_length_the_resource_does_not_own.c
int f(int *n, int *d, int *slot) { *n = 2; return 1; }
```

```click
import click::separation;
verifying "a_separation_does_not_outlive_a_write_to_a_length_the_resource_does_not_own.c";
resource part(n: int32*, d: int32*) { views *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot) {
    consumes part(n, d);
    owns *n;
    requires *n == 1;
    requires separate(part(n, d), memory(*slot));
} by {
    step();
    have separate(part(n, d), memory(*slot)) by close();
    step();
    close();
}
```

```expect
fail: could not establish `separate(part(n, d), memory(slot[0..1]))`
```
