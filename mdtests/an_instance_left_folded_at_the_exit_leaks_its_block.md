# An instance left folded at the exit leaks its block

`drop` consumes a box and does nothing with it. The block inside is neither
returned nor freed.

```c filename=an_instance_left_folded_at_the_exit_leaks_its_block.c
void drop(int32* p) { }
```

```click
resource box(p: int32*) {
    field v: int32;
    owns allocation(p, 4);
    owns *p;
    fact *p == v;
}

verifying "an_instance_left_folded_at_the_exit_leaks_its_block.c";

void drop(int32* p) {
    consumes b: box(p);
}
```

```expect
fail: may still own a live allocation
```
