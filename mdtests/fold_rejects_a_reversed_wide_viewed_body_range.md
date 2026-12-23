# A fold cannot package a reversed 64-bit viewed range

The 64-bit form of `fold_rejects_a_reversed_viewed_body_range.md`:
`p[2..1]` lies inside `p[0..4]` by its endpoints, but the folded resource
states `j <= k`.

```c filename=reversed.c
#include <stddef.h>
int f(int *p, size_t j, size_t k) { return 0; }
```

```click
resource buf(p: int32*, j: uint64, k: uint64) { views p[j..k]; }

verifying "reversed.c";

int32 f(int32 *p, uint64 j, uint64 k) {
    requires j == 2u64;
    requires k == 1u64;
    views p[0u64..4u64];
} by {
    fold(buf(p, j, k));
}
```

```expect
fail: missing resource fact `views p[j..k]`
```
