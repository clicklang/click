# A fold packages a symbolic range whose order is known

The true control for `fold_rejects_a_reversed_owned_body_range.md` and its
viewed forms: with `0 <= k` the folded prefix is a real part of `p[0..n]`, and
the residue `p[k..n]` is exactly the rest. An empty prefix is allowed.

```c filename=ordered.c
#include <stddef.h>
void store(int *p, int k, int n) { p[k] = 7; }
int view(int *p, int k) { return 0; }
int wide(int *p, size_t j, size_t k) { return 0; }
```

```click
resource buf(p: int32*, k: int32) { owns p[0..k]; }
resource seen(p: int32*, k: int32) { views p[0..k]; }
resource window(p: int32*, j: uint64, k: uint64) { views p[j..k]; }

verifying "ordered.c";

void store(int32 *p, int32 k, int32 n) {
    requires 0 <= k;
    requires k < n;
    owns p[0..n];
} by {
    fold(buf(p, k));
    step();
    unfold(buf(p, k));
    step_until(function.exit);
    close();
}

int32 view(int32 *p, int32 k) {
    requires 0 <= k;
    requires k <= 4;
    views p[0..4];
    ensures result == 0;
} by {
    fold(seen(p, k));
}

int32 wide(int32 *p, uint64 j, uint64 k) {
    requires j <= k;
    requires k <= 4u64;
    views p[0u64..4u64];
    ensures result == 0;
} by {
    fold(window(p, j, k));
}
```

```expect
pass
```
