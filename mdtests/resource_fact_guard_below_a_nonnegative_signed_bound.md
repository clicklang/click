# A guard below a signed bound known to be nonnegative bounds its index

The comparison converts `x` to the unsigned type of `k`, which keeps a
nonnegative value. An `int32` index with a signed start may have an unsigned end.

```c filename=resource_fact_guard_below_a_nonnegative_signed_bound.c
int f(int *p, int x) { return 1; }
```

```click
verifying "resource_fact_guard_below_a_nonnegative_signed_bound.c";

resource r(p: int32*, x: int32) {
    owns p[0..1];
    fact 0 <= x;
    fact x <= 1;
    fact forall (k: uint32) { k < x implies p[k] == 1 };
}

resource s(p: int32*, n: uint32) {
    owns p[0u32..n];
    fact forall (k: int32) { 0 <= k and k < n implies p[k] == 1 };
}

resource t(p: int32*, x: int32) {
    owns p[0..1];
    fact x <= 1;
    fact forall (k: uint32) { to_integer(k) < to_integer(x) implies p[k] == 1 };
}

resource u(p: int32*, x: int32) {
    owns p[0..1];
    fact x <= 1;
    fact forall (k: uint8) { k < x implies p[k] == 1 };
}

int32 f(int32* p, int32 x) {
    owns r(p, x);
    ensures result == 1;
} by {
    unfold(r(p, x));
    fold(r(p, x));
    step();
}
```

```expect
pass
```
