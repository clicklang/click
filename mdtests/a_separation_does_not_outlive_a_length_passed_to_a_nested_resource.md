# A separation does not outlive a length passed to a nested resource

The length is read by index, `n[3]`, and passed to `cells`. After the store the
resource covers `d[1]` too.

```c filename=a_separation_does_not_outlive_a_length_passed_to_a_nested_resource.c
int f(int *n, int *d, int *slot) { n[3] = 2; return 1; }
```

```click
import click::separation;
verifying "a_separation_does_not_outlive_a_length_passed_to_a_nested_resource.c";
resource cells(d: int32*, k: int32) { owns d[0..k]; }
resource vec(n: int32*, d: int32*) { owns n[3]; owns cells(d, n[3]); }
int32 f(int32* n, int32* d, int32* slot) {
    owns vec(n, d);
    consumes d[1..2];
    requires n[3] == 1;
    requires separate(vec(n, d), memory(*slot));
    ensures separate(vec(n, d), memory(*slot));
} by {
    unfold(vec(n, d));
    unfold(cells(d, 1));
    step();
    fold(cells(d, 2));
    fold(vec(n, d));
    have separate(vec(n, d), memory(*slot)) by close();
    step();
    close();
}
```

```expect
fail: could not establish `separate(vec(n, d), memory(slot[0..1]))`
```
