# A restored pointer does not authorize its pointee

`g` stores an arbitrary `tag` and a caller-supplied `int *p` into a heap
record, copies all its bytes through a 16-byte heap buffer into a distinct
heap record, and loads `*dst->target`, with no clause over `p`'s storage. The
byte round trip still restores `dst->target` with its identity (as in
[`byte_representation_roundtrip.md`](byte_representation_roundtrip.md), where
the function owns the pointee and the load succeeds). The load of `*dst->target`
needs authority over what it points to, and nothing in the function holds it. Copying a
pointer's representation copies the address and its allocation identity,
never its pointee's resource.

```c filename=restored_pointer_needs_authority.c
void *malloc(unsigned long size);
void free(void *ptr);
void *memcpy(void *dest, const void *src, unsigned long n);

struct record {
    unsigned int tag;
    int *target;
};

int g(unsigned int tag, int *p, int **restored) {
    struct record *src = malloc(sizeof(struct record));
    if (src == 0) {
        return -1;
    }
    unsigned char *buf = malloc(16);
    if (buf == 0) {
        free(src);
        return -1;
    }
    struct record *dst = malloc(sizeof(struct record));
    if (dst == 0) {
        free(src);
        free(buf);
        return -1;
    }
    src->tag = tag;
    src->target = p;
    memcpy(buf, (unsigned char *)(void *)src, sizeof(struct record));
    memcpy((unsigned char *)(void *)dst, buf, sizeof(struct record));
    *restored = dst->target;
    int out = dst->tag + *dst->target;
    free(src);
    free(buf);
    free(dst);
    return out;
}
```

```click
import click::bytes;

verifying "restored_pointer_needs_authority.c";

int32 g(uint32 tag, int32 *p, int32 **restored) {
    owns restored[0..1];
    requires tag <= 1000;
    ensures result == -1 or restored[0] == p;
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
    apply(bytes::decode_unsigned(&src->tag));
    apply(bytes::decode_pointer(&src->target));
    have defined(src->tag) by { close(); }
    have defined(src->target) by { close(); }
    step();
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 0u64, 4u64));
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 8u64, 8u64));
    step();
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 0u64, 4u64));
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 8u64, 8u64));
    apply(bytes::decode_unsigned(&dst->tag));
    have defined(dst->tag) by { close(); }
    apply(bytes::decode_pointer(&dst->target));
    have defined(dst->target) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `views dst->target[0..1]`
```
