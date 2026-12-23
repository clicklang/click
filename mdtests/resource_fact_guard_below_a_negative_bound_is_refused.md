# A guard below a negative bound compared as unsigned does not bound its index

`k < x` converts `x` to `uint32`, so at `x == -1` it admits `k == 1`, although
`x <= 1` holds. The resource owns only `p[0]`, so `p[1]` could change while it is
folded: `f` returns 2.

```c filename=resource_fact_guard_below_a_negative_bound_is_refused.c
int g(int *p, int x) { return p[1]; }
int f(int *p, int x) { p[1] = 2; return g(p, x); }
```

```click
verifying "resource_fact_guard_below_a_negative_bound_is_refused.c";

resource r(p: int32*, x: int32) {
    owns p[0..1];
    fact x <= 1;
    fact forall (k: uint32) { k < x implies (k == 1u32 implies p[k] == 1) };
}

int32 g(int32* p, int32 x) {
    requires x == -1;
    owns p[1..2];
    owns r(p, x);
    ensures result == 1;
} by {
    have 1u32 < x;
    instantiate(forall (k: uint32) { k < x implies (k == 1u32 implies p[k] == 1) }, 1u32);
    have p[1] == 1;
    step();
}

int32 f(int32* p, int32 x) {
    requires x == -1;
    owns p[1..2];
    consumes p[0..1];
    requires p[1] == 1;
    produces r(p, x);
    ensures result == 1;
} by {
    have forall (k: uint32) { k < x implies (k == 1u32 implies p[k] == 1) };
    fold(r(p, x));
    step();
    step(g);
    step();
}
```

```expect
fail: resource `r` fact reads `p[k]` without a covering contained memory resource with current read authority
```
