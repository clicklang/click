# A signed index above an unsigned start may still be negative

`0u32 <= k` converts `k` and so holds for every `k`. At `n == 4294967295u32` the
guard admits `k == -2`, and `p[-2]` is outside `p[0u32..n]`.

```c filename=resource_fact_signed_index_above_an_unsigned_start_is_refused.c
int f(unsigned char *p) { return 1; }
```

```click
verifying "resource_fact_signed_index_above_an_unsigned_start_is_refused.c";

resource r(p: uint8*, n: uint32) {
    owns p[0u32..n];
    fact forall (k: int32) { 0u32 <= k and k < n implies p[k] == 1u8 };
}

int32 f(uint8* p) { ensures result == 1; }
```

```expect
fail: resource `r` fact reads `p[k]` without a covering contained memory resource with current read authority
```
