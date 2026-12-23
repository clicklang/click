# A resource's index may not read a cell the resource does not own

Which cell `pick(n, buf)` owns would change with `*n`, which another owner can
write.

```c filename=resource_index_reads_a_cell_it_does_not_own_rejected.c
int f(int *p) {
    return 0;
}
```

```click
resource pick(n: int32*, buf: int32*) {
    owns *(buf + *n);
}
```

```expect
fail: resource `pick` base reads `*n` without a covering contained memory resource with current read authority
```
