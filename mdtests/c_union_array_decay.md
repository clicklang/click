# Return a pointer to a union's inline array

The array decays even when the union's storage is uninitialized.

```c filename=inline_array.c
struct text {
    long len;
    union {
        char *heap;
        char bytes[1];
    } storage;
};

static inline struct text *as_text(struct text *p) {
    return p;
}

char *inline_data(struct text *p) {
    return as_text(p)->storage.bytes;
}

char *inline_end(struct text *p) {
    return p->storage.bytes + 1;
}
```

```click
verifying "inline_array.c";

char *inline_data(struct text *p) {
    owns uninitialized(p->storage);
    ensures result == &p->storage.bytes[0];
}

char *inline_end(struct text *p) {
    owns uninitialized(p->storage);
    ensures result == &p->storage.bytes[1];
}
```

```expect
pass
```
