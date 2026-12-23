# an indexed store through a parameter reaches a loaded pointer's element

The indexed form of
[`a_store_through_a_parameter_reaches_the_cell_a_loaded_pointer_wrote.md`](a_store_through_a_parameter_reaches_the_cell_a_loaded_pointer_wrote.md):
`r[i]` and `q[i]` are one element, so the function returns 2.

```c filename=t.c
int g(int **pp, int *q, int i) {
    int *r = *pp;
    r[i] = 1;
    q[i] = 2;
    return r[i];
}
```

```click
verifying "t.c";

int32 g(int32 **pp, int32 *q, int32 i) {
    views pp[0..1];
    owns q[0..4];
    requires 0 <= i;
    requires i < 4;
    requires *pp == q;
    ensures result == 1;
}
```

```expect
fail: result == 1
```
