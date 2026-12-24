# A resource's bound may not read a cell the resource does not own

`run` folds `arr(n, b)` while `*n` is 1, so it holds `b[0]` alone. `f` raises `*n`
to 2 and would unfold two cells, one of them `run`'s own `b[1]`. The program
returns 7, not 0.

```c filename=resource_bound_reads_a_cell_it_does_not_own_rejected.c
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
resource arr(n: int32*, buf: int32*) {
    owns buf[0..*n];
}

verifying "resource_bound_reads_a_cell_it_does_not_own_rejected.c";

void f(int32* n, int32* buf, int32* other) {
    consumes *n;
    consumes arr(n, buf);
    owns other[0..1];
    ensures other[0] == old(other[0]);
} by {
    step();
    unfold(arr(n, buf));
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
    fold(arr(&n, b));
    step();
    step();
    close();
}
```

```expect
fail: resource `arr` bound reads `*n` without a covering contained memory resource with current read authority
```
