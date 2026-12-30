# A defined byte mutation proves the changed observation

This is the frozen `rep_copy.c` round trip
(`examples/byte-representation/rep_copy.c`) with one defined byte write between
the two copies: `buf[0] = 1;` overwrites the low byte of the copied `tag`.
Under the target's little-endian byte order the kernel updates the typed
`unsigned int` cell at buffer offset 0 in place,
`(v & ~0xFF) | 1`, instead of forgetting it, so the second copy carries the
changed tag into `dst` and the observation becomes `1 + 7 == 8`.

The pointer cell at buffer offset 8 is untouched, so `*dst->target` still
reads the live pointee. The original `result == 18` contract would now be
false; this fixture proves the changed one.

```c filename=byte_mutation.c
void *malloc(unsigned long size);
void free(void *ptr);
void *memcpy(void *dest, const void *src, unsigned long n);

struct record {
    unsigned int tag;
    int *target;
};

int f(void) {
    int *pointee = malloc(sizeof(int));
    if (pointee == 0) {
        return -1;
    }
    struct record *src = malloc(sizeof(struct record));
    if (src == 0) {
        free(pointee);
        return -1;
    }
    unsigned char *buf = malloc(16);
    if (buf == 0) {
        free(pointee);
        free(src);
        return -1;
    }
    struct record *dst = malloc(sizeof(struct record));
    if (dst == 0) {
        free(pointee);
        free(src);
        free(buf);
        return -1;
    }
    *pointee = 7;
    src->tag = 11u;
    src->target = pointee;
    memcpy(buf, (unsigned char *)(void *)src, sizeof(struct record));
    buf[0] = 1;
    memcpy((unsigned char *)(void *)dst, buf, sizeof(struct record));
    int out = dst->tag + *dst->target;
    free(pointee);
    free(src);
    free(buf);
    free(dst);
    return out;
}
```

```click
import click::bytes;

verifying "byte_mutation.c";

int f() {
    ensures result == 8 or result == -1;
} by {
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step();
    step();
    branch {
        true => { step_until(function.exit); close(); }
        false => {}
    }
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_unsigned(&src->tag));
    apply(bytes::decode_pointer(&src->target));
    have defined(src->tag) by { close(); }
    have defined(src->target) by { close(); }
    have src->tag == 11u32 by { close(); }
    apply(bytes::uint32_little_endian(&src->tag));
    apply(bytes::defined_unsigned(&src->tag));
    have to_integer((src as (uint8*))[3]) < 1 by { close(); }
    have to_integer((src as (uint8*))[2]) < 1 by { close(); }
    have to_integer((src as (uint8*))[1]) < 1 by { close(); }
    have (src as (uint8*))[0] == 11u8 by { close(); }
    have (src as (uint8*))[1] == 0u8 by { close(); }
    have (src as (uint8*))[2] == 0u8 by { close(); }
    have (src as (uint8*))[3] == 0u8 by { close(); }
    have defined((src as (uint8*))[0]) by {
        instantiate(forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined((&src->tag as (uint8*))[k]) }, 0u64);
        close();
    }
    have defined((src as (uint8*))[1]) by {
        instantiate(forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined((&src->tag as (uint8*))[k]) }, 1u64);
        close();
    }
    have defined((src as (uint8*))[2]) by {
        instantiate(forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined((&src->tag as (uint8*))[k]) }, 2u64);
        close();
    }
    have defined((src as (uint8*))[3]) by {
        instantiate(forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined((&src->tag as (uint8*))[k]) }, 3u64);
        close();
    }
    step();
    apply(bytes::representation_byte(buf, at(call(memcpy, 0).entry, src as (uint8*)), 0u64, 16u64, 1u64));
    apply(bytes::copied_byte(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 1u64));
    apply(bytes::representation_byte(buf, at(call(memcpy, 0).entry, src as (uint8*)), 0u64, 16u64, 2u64));
    apply(bytes::copied_byte(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 2u64));
    apply(bytes::representation_byte(buf, at(call(memcpy, 0).entry, src as (uint8*)), 0u64, 16u64, 3u64));
    apply(bytes::copied_byte(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 3u64));
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 8u64, 8u64));
    step();
    apply(click::separation::separate_adjacent_ranges(buf, 0u64, 8u64, 16u64));
    have separate(memory(buf[0]), memory(buf[8u64..16u64])) by {
        have contains(memory(buf[0u64..8u64]), memory(buf[0])) by { close(); }
        have contains(memory(buf[8u64..16u64]), memory(buf[8u64..16u64])) by { close(); }
        apply(click::separation::separate_restrict(memory(buf[0u64..8u64]), memory(buf[8u64..16u64]), memory(buf[0]), memory(buf[8u64..16u64])));
        close();
    }
    have separate(statement(12).footprint, memory(buf[8u64..16u64])) by {
        deduce(separate(memory(buf[0]), memory(buf[8u64..16u64])));
    }
    have representation(buf, 8u64, 16u64) == at(statement(12).entry, representation(buf, 8u64, 16u64)) by { close(); }
    apply(bytes::representation_shift(buf, 8u64, 8u64));
    apply(bytes::representation_shift(at(statement(12).entry, buf), 8u64, 8u64));
    have defined(buf[0]) by { close(); }
    have defined(buf[1]) by { close(); }
    have defined(buf[2]) by { close(); }
    have defined(buf[3]) by { close(); }
    step();
    apply(bytes::representation_byte(dst as (uint8*), at(call(memcpy, 1).entry, buf), 0u64, 16u64, 0u64));
    apply(bytes::copied_byte(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 0u64));
    apply(bytes::representation_byte(dst as (uint8*), at(call(memcpy, 1).entry, buf), 0u64, 16u64, 1u64));
    apply(bytes::copied_byte(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 1u64));
    apply(bytes::representation_byte(dst as (uint8*), at(call(memcpy, 1).entry, buf), 0u64, 16u64, 2u64));
    apply(bytes::copied_byte(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 2u64));
    apply(bytes::representation_byte(dst as (uint8*), at(call(memcpy, 1).entry, buf), 0u64, 16u64, 3u64));
    apply(bytes::copied_byte(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 3u64));
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 8u64, 8u64));
    have forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined((&dst->tag as (uint8*))[k]) } by { close(); }
    apply(bytes::defined_unsigned(&dst->tag));
    have defined(dst->tag) by { close(); }
    apply(bytes::uint32_little_endian(&dst->tag));
    have dst->tag == 1u32 by { close(); }
    apply(bytes::decode_pointer(&dst->target));
    have defined(dst->target) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
