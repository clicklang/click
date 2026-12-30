# Bytes of a copied integer read back through the buffer

The C below is the frozen `rep_copy.c` round trip
(`examples/byte-representation/rep_copy.c`) cut after its first `memcpy`: the
record's bytes are in the `unsigned char` buffer, and each function reads one
of them. The representation copy planted `tag` as a typed `unsigned int` cell
at buffer offset 0, so `buf[0]` and `buf[1]` land inside that cell rather than
on cells of their own.

The kernel's byte view of integer cells answers them. Under the selected
target's little-endian byte order, byte `k` of an integer cell is
`(v >> 8k) & 0xFF`, so `buf[0]` reads `11` and `buf[1]` reads `0`. The view is
a bounded lookup of the containing cell in the buffer's own block; it is
target-dependent, and a big-endian environment has no view at all.

```c filename=byte_read.c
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
    int out = buf[0];
    free(pointee);
    free(src);
    free(buf);
    free(dst);
    return out;
}

int g(void) {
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
    int out = buf[1];
    free(pointee);
    free(src);
    free(buf);
    free(dst);
    return out;
}
```

```click
import click::bytes;

verifying "byte_read.c";

int f() {
    ensures result == 11 or result == -1;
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
    apply(bytes::representation_byte(buf, at(call(memcpy, 0).entry, src as (uint8*)), 0u64, 16u64, 0u64));
    apply(bytes::copied_byte(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 0u64));
    step_until(function.exit);
    close();
}

int g() {
    ensures result == 0 or result == -1;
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
    step_until(function.exit);
    close();
}
```

```expect
pass
```
