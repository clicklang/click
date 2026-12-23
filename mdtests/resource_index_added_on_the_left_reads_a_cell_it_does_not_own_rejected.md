# An index is an index on either side of the `+`

`*n + buf` is the same place as `buf + *n`, so `*n` needs the same authority.

```c filename=index_left.c
int f(int *p) {
    return 0;
}
```

```click
resource pick(n: int32*, buf: int32*) {
    owns *(*n + buf);
}
```

```expect
fail: resource `pick` base reads `*n` without a covering contained memory resource with current read authority
```
