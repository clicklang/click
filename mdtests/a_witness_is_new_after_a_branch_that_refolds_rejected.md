# a branch arm may close a resource with another witness

One arm stores another cell and closes `h(n, w)` with it. After the branch the
witness is that of whichever arm ran, so `a == b` does not hold.

```c filename=witness_after_branch.c
int g(unsigned long *n, unsigned long w, int *q, int c) {
    unsigned long a;
    unsigned long b;
    a = n[1];
    if (c) {
        n[0] = 8;
        n[1] = (unsigned long)q;
    }
    b = n[1];
    if (a == b) return 5;
    return 7;
}
```

```click
resource h(n: uint64*, w: uint64) {
    owns n[0..2];
    let cell: int32* where w == address(cell) + n[0] and n[1] == address(cell);
}

resource can(q: int32*, w: uint64) {
    fact w == address(q) + 8u64;
}

verifying "witness_after_branch.c";

int32 g(uint64* n, uint64 w, int32* q, int32 c) {
    consumes h(n, w);
    consumes can(q, w);
    produces n[0..2];
    ensures result == 5;
} by {
    step();
    step();
    unfold(h(n, w));
    step();
    branch ensuring { owns h(n, w); } {
        true => {
            unfold(can(q, w));
            step();
            step();
            fold(h(n, w));
        }
        false => {
            fold(h(n, w));
        }
    }
    unfold(h(n, w));
    step();
    have a == b by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `a == b`
```
