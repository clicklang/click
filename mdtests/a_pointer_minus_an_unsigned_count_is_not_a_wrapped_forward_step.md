# A pointer minus an unsigned count is not a wrapped forward step

`p - i` with `i == 1` is the element before `p`, so `prev` returns 1. Reading
the step as `p + (0 - i)` in `uint32` put `q` 4294967295 elements after `p`
and proved that it returns 0.

```c filename=prev.c
int prev(int *p, int *q, unsigned int i) { return q == p - 1; }
```

```click
theorem distinct(p: int32*, i: uint64) {
    requires i != 0u64;
    requires i <= 4294967296u64;
    ensures p + i != p by { close(); }
}
theorem far(p: int32*, q: int32*) {
    requires q == p + 4294967295u32;
    requires q == p - 1;
    ensures false by {
        have q + 1 == (p + 4294967295u32) + 1 by { close(); }
        have q + 1 == (p - 1) + 1 by { close(); }
        have (p + 4294967295u32) + 1 == p + 4294967296u64 by { close(); }
        have (p - 1) + 1 == p by { close(); }
        have p + 4294967296u64 != p by { apply(distinct(p, 4294967296u64)); close(); }
        close();
    }
}
verifying "prev.c";
int32 prev(int32* p, int32* q, uint32 i) {
    requires i == 1u32;
    requires q == p - i;
    owns p[-1..1];
    ensures result == 0;
} by {
    have q == p + 4294967295u32 by { close(); }
    if q == p - 1 {
        apply(far(p, q));
        step_until(function.exit); close();
    } else {
        step_until(function.exit); close();
    }
}
```

```expect
fail: could not establish `q == (p + 4294967295u32)`
```
