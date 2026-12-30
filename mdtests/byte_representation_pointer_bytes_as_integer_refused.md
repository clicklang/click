# Pointer bytes copied onto an integer field give an unknown integer

The reverse of
[`byte_representation_integer_bytes_as_pointer_refused.md`](byte_representation_integer_bytes_as_pointer_refused.md).
A `struct record` whose `target` field points at a live `int` is copied, all
`sizeof(struct record)` bytes, onto a `struct word_record` whose field at the
same offset is an `unsigned long`. A pointer's bytes are written when the pointer
is, so `dst->bits` may be read. Nothing says what integer they make, not even
that it is not zero.

```c filename=pointer_bytes_as_integer.c
void *malloc(unsigned long size);
void free(void *ptr);
void *memcpy(void *dest, const void *src, unsigned long n);
struct record { unsigned int tag; int *target; };
struct word_record { unsigned int tag; unsigned long bits; };
int f(void) {
    int *pointee = malloc(sizeof(int));
    if (pointee == 0) { return -1; }
    struct record *src = malloc(sizeof(struct record));
    if (src == 0) { free(pointee); return -1; }
    struct word_record *dst = malloc(sizeof(struct word_record));
    if (dst == 0) { free(pointee); free(src); return -1; }
    *pointee = 7;
    src->tag = 11u;
    src->target = pointee;
    memcpy((unsigned char *)(void *)dst, (unsigned char *)(void *)src, sizeof(struct record));
    int out = dst->bits != 0ul;
    free(pointee); free(src); free(dst);
    return out;
}
```

```click
import click::bytes;

verifying "pointer_bytes_as_integer.c";

int f() {
    ensures result == 1 or result == -1;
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
    step_until(call(memcpy, 0).entry);
    apply(bytes::defined_pointer(&src->target));
    have defined(src->target) by { close(); }
    have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((((&src->target) as Pointer) as (uint8*))[k]) } by { close(); }
    step();
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 8u64, 8u64));
    apply(bytes::copied_bytes(((&dst->bits) as Pointer) as (uint8*), at(call(memcpy, 0).entry, ((&src->target) as Pointer) as (uint8*)), 8u64));
    apply(bytes::defined_unsigned(&dst->bits));
    have defined(dst->bits) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 1 or result == -1` failed
```
