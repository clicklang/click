# A separation of a refolded instance does not outlive its length

The store makes the vector cover `d[1]`, which is `*slot`. Refolding under the same
name does not make the new `v` separate from it.

```c filename=a_separation_of_a_refolded_instance_does_not_outlive_its_length.c
void f(int *n, int *d, int *slot) { *n = 2; }
```

```click
verifying "a_separation_of_a_refolded_instance_does_not_outlive_its_length.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) {
    consumes v: vec(n, d);
    consumes d[1..2];
    requires *n == 1;
    requires slot == &d[1];
    requires separate(v, memory(*slot));
    produces *n;
    produces d[0..2];
} by {
    unfold(v);
    step();
    fold(v);
    have separate(v, memory(*slot)) by close();
    unfold(v);
    step();
    close();
}
```

```expect
fail: could not establish `separate(v, memory(
```
