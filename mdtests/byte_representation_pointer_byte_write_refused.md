# A byte write into a copied pointer loses the pointer

This is the frozen `rep_copy.c` round trip
(`examples/byte-representation/rep_copy.c`) with `buf[8] = 0;` between the two
copies: a defined write of the first byte of the copied `target` pointer. The
eight bytes at `buf + 8` no longer equal the pointer's snapshot, so the second
copy does not give `dst->target` a pointer: `defined(dst->target)` cannot be
shown. The overwritten pointer is not reconstructed from its remaining bytes.

```c filename=pointer_byte_write.c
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
    buf[8] = 0;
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

verifying "pointer_byte_write.c";

int f() {
    ensures result == 18 or result == -1;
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
    step();
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 0u64, 4u64));
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 8u64, 8u64));
    step();
    step();
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 0u64, 4u64));
    apply(bytes::representation_part(dst as (uint8*), at(call(memcpy, 1).entry, buf), 16u64, 8u64, 8u64));
    apply(bytes::decode_pointer(&dst->target));
    have defined(dst->target) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `defined(dst->target)`
```
