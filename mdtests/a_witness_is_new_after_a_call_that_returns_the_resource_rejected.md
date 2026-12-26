# a call that returns a resource may have changed its witness

`set` closes `h(n, w)` with another cell. The resource has the same arguments
before and after the call, but not the same witness, so `a == b` is false. `run`
returns 7.

```c filename=witness_after_call.c
void set(unsigned long *n, unsigned long w, int *q) {
    n[0] = 8;
    n[1] = (unsigned long)q;
}

int g(unsigned long *n, unsigned long w, int *q) {
    unsigned long a;
    unsigned long b;
    a = n[1];
    set(n, w, q);
    b = n[1];
    if (a == b) return 5;
    return 7;
}

int run(void) {
    int x[4];
    unsigned long n[2];
    n[0] = 0;
    n[1] = (unsigned long)(x + 2);
    return g(n, (unsigned long)(x + 2), x);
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

verifying "witness_after_call.c";

void set(uint64* n, uint64 w, int32* q) {
    consumes n[0..2];
    requires w == address(q) + 8u64;
    produces h(n, w);
} by {
    step();
    step();
    fold(h(n, w));
    step_until(function.exit);
    close();
}

int32 g(uint64* n, uint64 w, int32* q) {
    consumes h(n, w);
    consumes can(q, w);
    produces n[0..2];
    ensures result == 5;
} by {
    step();
    step();
    unfold(h(n, w));
    step();
    unfold(can(q, w));
    step(set);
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
