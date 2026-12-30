# Const-source copy preserves ownership for the terminator

`dst` owns 32 bytes, so it is not null. `src[0..n]` may be empty, which says
nothing about `src`, so the contract states it: C requires a non-null source
even for a count of zero.

```c filename=memcpy_const_source_terminator.c
#include <string.h>
void copy_prefix(char *dst, const char *src, unsigned long n) {
    memcpy(dst, src, n);
    dst[n] = '\0';
}
```

```click
import click::bytes;

verifying "memcpy_const_source_terminator.c";
void copy_prefix(char* dst, const char* src, uint64 n) {
    requires n < 32u64;
    requires n == 0u64 implies src != 0;
    views src[0u64..n];
    owns dst[0u64..32u64];
    requires separate(memory(dst[0u64..32u64]), memory(src[0u64..n]));
    ensures dst[n] == '\0';
} by {
    apply(click::separation::viewable_offset_nonnull(dst, 0u64, 32u64, 0u64));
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
    have 0u64 <= n by { close(); }
    have contains(memory(dst[0u64..32u64]), memory(dst[n])) by {
        apply(click::separation::contains_element(dst, 0u64, 32u64, n));
    }
    have contains(memory(src[0u64..n]), memory(src[0u64..n])) by {
        apply(click::separation::contains_refl(memory(src[0u64..n])));
    }
    have separate(memory(dst[n]), memory(src[0u64..n])) by {
        apply(click::separation::separate_restrict(memory(dst[0u64..32u64]), memory(src[0u64..n]), memory(dst[n]), memory(src[0u64..n])));
    }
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
}
```

```expect
pass
```
