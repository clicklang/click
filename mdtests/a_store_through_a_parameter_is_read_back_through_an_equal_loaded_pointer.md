# a store through a parameter is read back through an equal loaded pointer

The true twin of
[`a_store_through_a_parameter_reaches_the_cell_a_loaded_pointer_wrote.md`](a_store_through_a_parameter_reaches_the_cell_a_loaded_pointer_wrote.md):
the read through `r` sees the value stored through `q`.

```c filename=t.c
int g(int **pp, int *q) {
    int *r = *pp;
    *r = 1;
    *q = 2;
    return *r;
}
```

```click
verifying "t.c";

int32 g(int32 **pp, int32 *q) {
    views pp[0..1];
    owns q[0..1];
    requires *pp == q;
    ensures result == 2;
}
```

```expect
pass
```
