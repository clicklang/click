# A zero word does not make a tagged witness null

`h(n, w)` says that `w` is the address of some `cell` plus `n[0]`. When `w`
is zero, the witness is null only if `n[0]` is zero too, which the body does
not say.

```c filename=witness_null_word.c
int f(unsigned long *n) {
    return 7;
}
```

```click
resource h(n: uint64*, w: uint64) {
    owns n[0..1];
    let cell: int32* where w == address(cell) + n[0];
}

verifying "witness_null_word.c";

int32 f(uint64* n) {
    consumes h(n, 0u64);
    produces n[0..1];
    ensures result == 7;
} by {
    let { cell: c } = unfold(h(n, 0u64));
    have c == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `c == 0`
```
