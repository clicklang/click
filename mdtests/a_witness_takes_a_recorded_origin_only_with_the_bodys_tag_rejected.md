# A recorded origin with another tag is not the witness

`h` says that `w` is the address of some `cell` plus `n[0]`. `f` knows that
`w` is the address of `q` with no offset. That does not make `q` the
witness: `init` folds `h` with `n[0] == 8`, so the witness lies 8 bytes
before `q`. Taking `q` would prove `n[0] == 0`, and `f` would be proved to
return 5 where it returns 7.

```c filename=witness_origin_other_tag.c
void init(unsigned long *n, int *q, unsigned long w) { n[0] = 8; }
int f(unsigned long *n, int *q, unsigned long w) {
    if ((unsigned long)q + n[0] == w) return 5;
    return 7;
}
int run(void) {
    int x[4];
    unsigned long n[1];
    x[0] = 0; x[1] = 0; x[2] = 0; x[3] = 0;
    n[0] = 0;
    init(n, x, (unsigned long)(x + 2));
    return f(n, x + 2, (unsigned long)(x + 2));
}
```

```click
resource h(n: uint64*, w: uint64) {
    owns n[0..1];
    let cell: int32* where w == address(cell) + n[0];
}

verifying "witness_origin_other_tag.c";

void init(uint64* n, int32* q, uint64 w) {
    requires w == address(q) + 8u64;
    consumes n[0..1];
    produces h(n, w);
} by {
    step();
    fold(h(n, w));
    step_until(function.exit);
    close();
}

int32 f(uint64* n, int32* q, uint64 w) {
    requires w == address(q);
    consumes h(n, w);
    produces n[0..1];
    ensures result == 5;
} by {
    unfold(h(n, w));
    have address(q) + n[0] == w by close();
    step_until(function.exit);
    close();
}

int32 run() { ensures result == 5; }
```

```expect
fail: could not establish `(address(q) + n[0]) == w`
```
