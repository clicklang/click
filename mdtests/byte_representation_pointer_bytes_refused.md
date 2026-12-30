# A byte of a copied pointer is unknown

This is the frozen `rep_copy.c` round trip
(`examples/byte-representation/rep_copy.c`) cut after its first `memcpy`, reading
`buf[8]`: the first byte of the copied `target` pointer. The byte is written, as
the pointer was, so it may be read, but nothing is known about its value.

[`byte_representation_pointer_byte_write_refused.md`](byte_representation_pointer_byte_write_refused.md)
writes that byte.

```c filename=pointer_byte_read.c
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
    int out = buf[8];
    free(pointee);
    free(src);
    free(buf);
    free(dst);
    return out;
}
```

```click
import click::bytes;

verifying "pointer_byte_read.c";

int f() {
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
    apply(bytes::defined_pointer(&src->target));
    have defined(src->target) by { close(); }
    step();
    apply(bytes::representation_part(buf, at(call(memcpy, 0).entry, src as (uint8*)), 16u64, 8u64, 8u64));
    apply(bytes::copied_byte(buf + 8u64, at(call(memcpy, 0).entry, src as (uint8*) + 8u64), 8u64, 0u64));
    have defined(buf[8]) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 0 or result == -1` failed
```
