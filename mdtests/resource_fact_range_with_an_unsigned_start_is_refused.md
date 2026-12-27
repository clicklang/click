# A resource fact over a `uint32` range is refused

The item of `(0u32..n).all` is a `uint32`, so every `p[k]` here lies in
`p[0u32..n]`. The check that a resource fact reads only what the resource owns
still takes the lower bound as if `k` could be negative, as in
[`resource_fact_signed_index_above_an_unsigned_start_is_refused.md`](resource_fact_signed_index_above_an_unsigned_start_is_refused.md),
so it refuses the fact.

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
