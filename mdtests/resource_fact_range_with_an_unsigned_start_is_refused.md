# An `int32` range item above an unsigned start may still be negative

The item of `(0u32..n).all` is an `int32` compared with each bound as C does, so
`0u32 <= k` holds for every `k`, as in
[`resource_fact_signed_index_above_an_unsigned_start_is_refused.md`](resource_fact_signed_index_above_an_unsigned_start_is_refused.md).

```c filename=resource_fact_range_with_an_unsigned_start_is_refused.c
int f(unsigned char *p) { return 1; }
```

```click
verifying "resource_fact_range_with_an_unsigned_start_is_refused.c";

resource r(p: uint8*, n: uint32) {
    owns p[0u32..n];
    fact (0u32..n).all(|k| { p[k] == 1u8 });
}

int32 f(uint8* p) { ensures result == 1; }
```

```expect
fail: resource `r` fact reads `p[k]` without a covering contained memory resource with current read authority
```
