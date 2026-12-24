# A resource's quantity may not read a cell the resource does not own

How many units `many(n, buf)` holds would change with `*n`, which another owner
can write.

```c filename=resource_quantity_reads_a_cell_it_does_not_own_rejected.c
int f(int *p) {
    return 0;
}
```

```click
resource unit(buf: int32*) {
    fact 0 == 0;
}

resource many(n: int32*, buf: int32*) {
    owns *n of unit(buf);
}
```

```expect
fail: could not lower resource `many` contained `*n of unit(buf)`
```
