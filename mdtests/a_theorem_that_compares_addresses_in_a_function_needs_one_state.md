# A comparison of addresses inside a function needs one state too

The statement compares no address itself. `equal_gap` does, one call down.

```c filename=a_theorem_that_compares_addresses_in_a_function_needs_one_state.c
void w(int *p) { p[0] = 1; }
```

```click
verifying "a_theorem_that_compares_addresses_in_a_function_needs_one_state.c";

function gap(a: int32*, b: int32*) -> int32 { if a == b { a[0] - b[0] } else { 0 } }

function equal_gap(a: int32*, b: int32*) -> int32 { gap(a, b) }

theorem no_gap(q: int32*, r: int32*) {
    ensures equal_gap(q, r) == 0 by {
        reveal(equal_gap(q, r));
        reveal(gap(q, r));
        if q == r { close(); } else { close(); }
    }
}

void w(int32* p) {
    owns p[0..1];
    requires p[0] == 7;
    ensures 0 == 1;
} by {
    step_until(function.exit);
    apply(no_gap(old(p), p));
    reveal(equal_gap(old(p), p));
    reveal(gap(old(p), p));
    close();
}
```

```expect
fail: theorem `no_gap` reads `q` and `r` and uses their addresses, so it holds for arrays of one state
```
