# A store through a cursor reports the missing machine bound

The proof owns the buffer and proves containment. The comparison
`i + 1u64 < n` uses mathematical addition. The store needs the bound on
the computed uint64 sum. Proving `to_integer(i + 1u64) < to_integer(n)`
before the step discharges that check.

```c filename=cell.c
#include <stddef.h>
void put(unsigned char *dst, unsigned char *out, size_t i, size_t n) {
    *out = 42;
}
```

```click
verifying "cell.c";
import click::separation;

void put(uint8* dst, uint8* out, size_t i, size_t n) {
    requires i < n;
    requires i + 1u64 < n;
    requires n <= 2147483647u64;
    owns dst[0u64..n];
    requires out == dst + (i + 1u64);
} by {
    have contains(memory(dst[0u64..n]), memory(dst[i + 1u64])) by {
        apply(click::separation::contains_element(dst, 0u64, n, i + 1u64));
    }
    have contains(memory(dst[0u64..n]), memory(out[0])) by {
        rewrite(out, dst + (i + 1u64));
        close();
    }
    step();
}
```

```expect
fail: required uint64 bound `to_integer(i + 1u64) < to_integer(n)`
```
