# A call on part of an unwritten buffer gives the whole buffer back

`sub` takes `k` bytes at a variable index and returns them unwritten. `whole`
took all of `b` as `uninitialized`, so it can return it. `beside` shows that a
byte it wrote past that part is still written.

```c filename=t.c
#include <stdint.h>
void sub(unsigned char *d, uint64_t n);
void whole(unsigned char *b, uint64_t i, uint64_t k, uint64_t n) { sub(b + i, k); }
int beside(unsigned char *b, uint64_t i, uint64_t k, uint64_t n) {
    if (n == 0) return 7;
    b[n - 1] = 1;
    if (n == 1) return 7;
    b[0] = 2;
    sub(b + i, k);
    return b[n - 1];
}
```

```click
import click::separation;

verifying "t.c";

extern void sub(uint8* d, uint64 n) {
    consumes uninitialized(d[0..n]);
    produces uninitialized(d[0..n]);
}

void whole(uint8* b, uint64 i, uint64 k, uint64 n) {
    requires i <= n;
    requires k <= n - i;
    consumes uninitialized(b[0..n]);
    produces uninitialized(b[0..n]);
}

int32 beside(uint8* b, uint64 i, uint64 k, uint64 n) {
    requires 0u64 < i;
    requires i <= n;
    requires k <= n - i;
    requires k != n - i;
    consumes uninitialized(b[0..n]);
    ensures result == 1 or result == 7;
} by {
    branch { true => { step(); close(); } false => {} }
    step();
    have defined(b[n - 1u64]) by { close(); }
    branch { true => { step(); close(); } false => {} }
    have n - 1u64 != 0u64 by { close(); }
    apply(separation::separate_elements(b, 0u64, n - 1u64));
    have defined(b[n - 1u64]) by { close(); }
    step();
    have defined(b[n - 1u64]) by { close(); }
    have b[n - 1u64] == 1u8 by { close(); }
    step();
    have to_integer(n - 1u64) == to_integer(n) - 1 by { close(); }
    have to_integer(i + k) <= to_integer(n - 1u64) by { close(); }
    have separate(memory(b[i..i + k]), memory(b[n - 1u64])) by {
        apply(separation::separate_adjacent_ranges(b, i, i + k, n));
        apply(separation::contains_element(b, i + k, n, n - 1u64));
        close();
    }
    have separate(memory((b + i)[0u64..k]), memory(b[n - 1u64])) by { close(); }
    have separate(call(sub, 0).footprint, memory(b[n - 1u64])) by { close(); }
    have defined(b[n - 1u64]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
