# Copied bytes stated through `result` need an explicit `transport`

`label_copy`'s pattern returning the count: `memcpy(dst, src, n)`, the
terminator at `dst[n]`, `return n`, and the copied bytes stated over
`result`. The proof shows the bytes written and leaves the claim to the implicit
closer, which transports a goal from earlier recorded points. A goal naming
`result` can be read only at function exit, so it has no earlier source to carry
the call's fact from, and the search misses promptly. The same claim with the
count named, or with `memcpy`'s postcondition carried to a `have` over `n`
(`memcpy_then_terminator_keeps_copied_bytes.md`), verifies.

```c filename=copy.c
#include <string.h>
unsigned long copy_r(char *dst, const char *src, unsigned long n) { memcpy(dst, src, n); dst[n] = '\0'; return n; }
```

```click
import click::bytes;
import click::separation;
verifying "copy.c";
uint64 copy_r(char* dst, const char* src, uint64 n) {
    views src[0u64..n];
    owns dst[0u64..n + 1u64];
    requires n < 32u64;
    requires n == 0u64 implies dst != 0;
    requires n == 0u64 implies src != 0;
    requires separate(memory(dst[0u64..n + 1u64]), memory(src[0u64..n]));
    ensures bytes::equal(dst, 0u64, src, 0u64, result);
} by {
    have forall (k: uint64) { 0u64 <= k and k < n implies defined((src as (uint8*))[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and k < n by { close(); }
                instantiate(forall (k: uint64) { 0u64 <= k and k < n implies defined(src[k]) }, k);
                apply(bytes::defined_signed(src + k));
            instantiate(forall (j: uint64) { 0u64 <= j and j < 1u64 implies defined(((src + k) as (uint8*))[j]) }, 0u64);
                close();
            }
        }
    }
    step();
    apply(bytes::copied_bytes(dst as (uint8*), old(src as (uint8*)), n));
    step();
    have forall (k: uint64) { 0u64 <= k and k < n implies defined((dst as (uint8*))[k]) } by {
        intro() {
            intro() {
                have 0u64 <= k and k < n by { close(); }
                instantiate(at(statement(1).entry, forall (k: uint64) { 0u64 <= k and k < n implies defined((dst as (uint8*))[k]) }), k);
                apply(click::separation::separate_elements(dst as (uint8*), n, k));
                have separate(statement(1).footprint, memory((dst as (uint8*))[k])) by {
                    deduce(separate(memory((dst as (uint8*))[n]), memory((dst as (uint8*))[k])));
                }
                close();
            }
        }
    }
    step();
}
```

```expect
fail: `ensures click::bytes::equal(dst, 0u64, src, 0u64, result)` failed
```
