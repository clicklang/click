# A nested resource's argument may not read a cell the resource does not own

The same program as in
[`resource_bound_reads_a_cell_it_does_not_own_rejected.md`](resource_bound_reads_a_cell_it_does_not_own_rejected.md),
with the length passed to a nested resource. The program returns 7, not 0.

```c filename=resource_argument_reads_a_cell_it_does_not_own_rejected.c
void f(int *n, int *buf, int *other) {
    *n = 2;
    buf[1] = 7;
}

int run(void) {
    int n;
    int b[2];
    n = 1;
    b[0] = 0;
    b[1] = 0;
    f(&n, b, b + 1);
    return b[1];
}
```

```click
resource cells(buf: int32*, length: int32) {
    owns buf[0..length];
}

resource arr(n: int32*, buf: int32*) {
    owns cells(buf, *n);
}

verifying "resource_argument_reads_a_cell_it_does_not_own_rejected.c";

void f(int32* n, int32* buf, int32* other) {
    consumes *n;
    consumes arr(n, buf);
    owns other[0..1];
    ensures other[0] == old(other[0]);
} by {
    step();
    unfold(arr(n, buf));
    unfold(cells(buf, 2));
    step();
    step();
    close();
}

int32 run() {
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    fold(cells(b, 1));
    fold(arr(&n, b));
    step();
    step();
    close();
}
```

```expect
fail: could not lower resource `arr` contained `cells(buf, *n)`
```
