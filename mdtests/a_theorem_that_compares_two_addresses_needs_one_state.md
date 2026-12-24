# A theorem that compares the addresses of arrays it reads needs one state

Equal addresses hold equal values only in one memory. Applied to the entry
array and the current one, this theorem would say `7 == 1`.

```c filename=a_theorem_that_compares_two_addresses_needs_one_state.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_that_compares_two_addresses_needs_one_state.c";

theorem equal_reads(q: int32*, r: int32*) {
    requires q == r;
    ensures q[0] == r[0] by { rewrite(q, r); close(); }
}

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures 0 == 1;
} by {
    step_until(function.exit);
    apply(equal_reads(old(p), p));
    close();
}
```

```expect
fail: theorem `equal_reads` reads `q` and `r` and uses their addresses, so it holds for arrays of one state
```
