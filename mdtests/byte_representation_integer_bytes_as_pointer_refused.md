# Integer bytes copied onto a pointer field are not a pointer

An `unsigned long` holds `4096`, and `memcpy` copies all eight of its bytes onto
the `int *target` field of a `struct record`. The copy is defined, and its
contract says the two ranges hold the same bytes. `bytes::decode_pointer` reads
a pointer from a snapshot, but only a snapshot of a pointer is known to hold
one: `bytes::written<uint64>` does not give `bytes::written<int32 *>`. So
`dst->target` is not shown to be `defined`, and nothing can dereference it. No
pointer origin is guessed from the integer's bytes.

[`byte_representation_pointer_bytes_as_integer_refused.md`](byte_representation_pointer_bytes_as_integer_refused.md)
copies a pointer onto an integer field.

```c filename=integer_bytes_as_pointer.c
void *malloc(unsigned long size);
void free(void *ptr);
void *memcpy(void *dest, const void *src, unsigned long n);
struct record { unsigned int tag; int *target; };
int f(void) {
    unsigned long *word = malloc(sizeof(unsigned long));
    if (word == 0) { return -1; }
    struct record *dst = malloc(sizeof(struct record));
    if (dst == 0) { free(word); return -1; }
    *word = 4096ul;
    dst->tag = 1u;
    memcpy((unsigned char *)(void *)&dst->target, (unsigned char *)(void *)word, sizeof(unsigned long));
    int out = *dst->target;
    free(word); free(dst);
    return out;
}
```

```click
import click::bytes;

verifying "integer_bytes_as_pointer.c";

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
    step_until(call(memcpy, 0).entry);
    apply(bytes::decode_unsigned(word));
    have defined(word[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&dst->target));
    have defined(dst->target) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `defined(dst->target)`
```
