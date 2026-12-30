# Copied bytes survive the terminator store after `memcpy`

After `memcpy`, writing the terminator at `dst[n]` leaves every copied
byte `dst[k]` with `k < n` unchanged. The source byte is separate from
the write footprints of both the call and the store. The proof preserves
those reads individually and instantiates `memcpy`'s postcondition at the
chosen index. Casting the `char *` arguments to `uint8 *` names the same
byte reads as the unfolded postcondition. `dst` owns at least the terminator
byte, so it is not null; `src[0..n]` may be empty, so the contract states that
`src` is not null then, as `memcpy` requires.

```c filename=copy.c
#include <string.h>
void copy_n(char *dst, const char *src, unsigned long n) { memcpy(dst, src, n); dst[n] = '\0'; }
```

```click
import click::bytes;
import click::separation;
verifying "copy.c";
void copy_n(char* dst, const char* src, uint64 n) {
    views src[0u64..n];
    owns dst[0u64..n + 1u64];
    requires n < 32u64;
    requires n == 0u64 implies src != 0;
    requires separate(memory(dst[0u64..n + 1u64]), memory(src[0u64..n]));
    ensures bytes::equal(dst, 0u64, src, 0u64, n);
} by {
    apply(separation::viewable_offset_nonnull(dst, 0u64, n + 1u64, 0u64));
    reveal(bytes::equal(dst, 0u64, src, 0u64, n));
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
    have bytes::equal(dst, 0u64, src, 0u64, n) by {
        reveal(bytes::equal(dst, 0u64, src, 0u64, n));
        have (0u64..n).all(|k| { (dst as (uint8 *))[0u64 + k] == (src as (uint8 *))[0u64 + k] }) by {
            intro() {
                have separate(memory((dst as (uint8 *))[n]), memory((dst as (uint8 *))[k])) by {
                    apply(separation::separate_elements(dst as (uint8 *), n, k));
                }
                have separate(statement(1).footprint, memory((dst as (uint8 *))[k])) by {
                    deduce(separate(memory((dst as (uint8 *))[n]), memory((dst as (uint8 *))[k])));
                }
                have (dst as (uint8 *))[k] == at(statement(1).entry, (dst as (uint8 *))[k]) by {
                    close();
                }
                instantiate(at(statement(1).entry, (0u64..n).all(|j| {
                    (dst as (uint8 *))[0u64 + j] == old((src as (uint8 *))[0u64 + j])
                })), k);
                apply(separation::contains_element(src as (uint8 *), 0u64, n, k));
                have contains(memory(dst[0u64..n]), statement(0).footprint) by { close(); }
                apply(separation::separate_restrict(
                    memory(dst[0u64..n]), memory(src[0u64..n]),
                    statement(0).footprint, memory((src as (uint8 *))[k])
                ));
                have at(statement(1).entry, (src as (uint8 *))[k]) == at(statement(0).entry, (src as (uint8 *))[k]) by { close(); }
                have at(statement(1).entry, (src as (uint8 *))[k]) == old((src as (uint8 *))[k]) by {
                    close();
                }
                apply(separation::contains_refl(memory((dst as (uint8 *))[n])));
                apply(separation::separate_restrict(
                    memory((dst as (uint8 *))[n]), memory(src[0u64..n]),
                    memory((dst as (uint8 *))[n]), memory((src as (uint8 *))[k])
                ));
                have separate(statement(1).footprint, memory((src as (uint8 *))[k])) by {
                    deduce(separate(memory((dst as (uint8 *))[n]), memory((src as (uint8 *))[k])));
                }
                have (src as (uint8 *))[k] == at(statement(1).entry, (src as (uint8 *))[k]) by {
                    close();
                }
                rewrite((src as (uint8 *))[k], at(statement(1).entry, (src as (uint8 *))[k]));
                rewrite(at(statement(1).entry, (src as (uint8 *))[k]), old((src as (uint8 *))[k]));
                rewrite((dst as (uint8 *))[k], at(statement(1).entry, (dst as (uint8 *))[k]));
                close();
            }
        }
        close();
    }
}
```

```expect
pass
```
