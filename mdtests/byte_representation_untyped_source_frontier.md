# An untyped representation copy does not establish a typed value

The proof does not say that the source's bytes are written, so the load of `dst->x`
after the copy is refused. Without a law that names a value, a copy never gives
its destination one.
The copy's proof uses the fresh destination's separation from the source view.

```c filename=scalar_untyped_memcpy.c
void *malloc(unsigned long size);
void free(void *ptr);
void *memcpy(void *dest, const void *src, unsigned long n);
struct box { unsigned int x; };
int h(unsigned char *raw) {
    struct box *dst = malloc(sizeof(struct box));
    if (dst == 0) { return -1; }
    memcpy((unsigned char *)(void *)dst, raw, sizeof(struct box));
    int out = (int)dst->x;
    free(dst);
    return out;
}
```

```click
verifying "scalar_untyped_memcpy.c";

int h(uint8 raw[]) {
    views raw[0..4];
    ensures result == 0 or result == -1;
} by {
    step();
    step();
    branch {
        true => {
            step();
            close();
        }
        false => {}
    }
    step() {
        requires separate(memory((dst as (uint8 *))[0..4]), memory(raw[0..4])) by { close(); }
    }
}
```

```expect
fail: read of uninitialized storage
```
