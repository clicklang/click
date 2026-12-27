# A separation of a held instance survives writes to other cells

The instance stays folded and owns the length its range is read from, so neither
store can change what it covers.

```c filename=a_separation_of_a_held_instance_survives_writes_to_other_cells.c
void f(int *n, int *d, int *q, int *slot) { *q = 1; *q = 2; }
```

```click
verifying "a_separation_of_a_held_instance_survives_writes_to_other_cells.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* q, int32* slot) {
    owns v: vec(n, d);
    owns *q;
    requires separate(v, memory(*slot));
    ensures separate(v, memory(*slot));
} by {
    step();
    have separate(v, memory(*slot)) by close();
    step();
    have separate(v, memory(*slot)) by close();
    step();
    close();
}
```

```expect
pass
```
