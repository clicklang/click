# A decayed union member pointer keeps the array's bounds

The union has room for a pointer, but its inline array has one element.

```c filename=inline_array_bounds.c
struct text {
    long len;
    union {
        char *heap;
        char bytes[1];
    } storage;
};

char *beyond_inline_end(struct text *p) {
    return p->storage.bytes + 2;
}
```

```click
verifying "inline_array_bounds.c";

char *beyond_inline_end(struct text *p) {
    views p->storage;
    ensures true;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
