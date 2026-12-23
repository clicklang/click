# A separation of a resource does not outlive a change of its length

`vec(n, d)` covers `d[0]` while `*n` is 1 and `d[0..2]` once `*n` is 2. The
precondition's separation speaks of the first, so it proves nothing about the
resource folded after the store: `slot` may be `&d[1]`.

```c filename=a_separation_of_a_refolded_resource_does_not_outlive_its_length.c
int f(int *n, int *d, int *slot) { *n = 2; return 1; }
```

```click
import click::separation;
verifying "a_separation_of_a_refolded_resource_does_not_outlive_its_length.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires *n == 1;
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
