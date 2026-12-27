# A separation of a refolded instance stays refused after a later write

The first store makes the vector cover `d[1]`, which is `*slot`. The store after the
refold is elsewhere, and does not date the new `v` back to the old one.

```c filename=a_separation_of_a_refolded_instance_stays_refused_after_a_later_write.c
void f(int *n, int *d, int *slot, int *q) { *n = 2; *q = 0; }
```

```click
verifying "a_separation_of_a_refolded_instance_stays_refused_after_a_later_write.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot, int32* q) {
    consumes v: vec(n, d);
    consumes d[1..2];
    owns *q;
    requires *n == 1;
    requires slot == &d[1];
    requires separate(v, memory(*slot));
    produces *n;
    produces d[0..2];
} by {
    unfold(v);
    step();
    fold(v);
    step();
    have separate(v, memory(*slot)) by close();
    unfold(v);
    step();
    close();
}
```

```expect
fail: could not establish `separate(v, memory(
```
