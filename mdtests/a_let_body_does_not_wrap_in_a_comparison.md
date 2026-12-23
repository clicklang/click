# Arithmetic in a `let` body does not wrap in a comparison

`fits` tests `n + 1 <= cap` with C's unsigned arithmetic, so it returns 1 for
the largest `n`, where the sum wraps to 0. The clause compares exact Integers,
so it is false there. The same clause written `n + 1 <= cap` is refused too
(`mdtests/a_let_body_in_a_comparison_is_exact.md` has the true clauses).

```c filename=fits.c
int fits(unsigned long n, unsigned long cap) { return n + 1 <= cap; }
```

```click
verifying "fits.c";

int32 fits(uint64 n, uint64 cap) {
    ensures result != 0 implies (let s = n; s + 1) <= cap;
}
```

```expect
fail: `ensures result != 0 implies (let s = n; to_integer(s) + 1) <= to_integer(cap)` failed for
```
