# A byte copy of a pointer equals it after the block is freed

`dst->target` is the pointer that two `memcpy` calls carried from `src->target`, so it equals `pointee`
before and after `free(pointee)`. `byte_representation_compare_before_free.md` compares them before it.

```c filename=freed_pointer_compare.c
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
    memcpy((unsigned char *)(void *)dst, buf, sizeof(struct record));
    free(pointee);
    int out = dst->target == pointee;
    free(src);
    free(buf);
    free(dst);
    return out;
}
```

```click
import click::bytes;

verifying "freed_pointer_compare.c";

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
pass
```
