# A resource's clauses may read the cells the resource owns

The length `*n` bounds the range and is passed to a nested resource. The body owns
`*n`, so nobody else can change it while the resource is folded. The clauses may
come in either order.

```c filename=resource_clauses_read_the_cells_they_own.c
int first(int *n, int *buf) {
    return buf[0];
}
```

```click
resource cells(buf: int32*, length: int32) {
    owns buf[0..length];
}

resource arr(n: int32*, buf: int32*) {
    owns *n;
    owns buf[0..*n];
    fact 1 <= *n;
}

resource nested(n: int32*, buf: int32*) {
    owns *n;
    owns cells(buf, *n);
}

resource nested_first(n: int32*, buf: int32*) {
    owns cells(buf, *n);
    owns *n;
}

verifying "resource_clauses_read_the_cells_they_own.c";

int32 first(int32* n, int32* buf) {
    owns arr(n, buf);
} by {
    unfold(arr(n, buf));
    step();
    fold(arr(n, buf));
    close();
}
```

```expect
pass
```
