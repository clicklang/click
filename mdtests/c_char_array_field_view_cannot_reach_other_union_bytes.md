# A view of a union array stays within the named member

```c filename=char_array_view_bounds.c
struct text {
    union {
        char *heap;
        char bytes[1];
    } storage;
};

void inspect(struct text *p) {}
```

```click
verifying "char_array_view_bounds.c";

void inspect(struct text *p) {
    views p->storage.bytes[0..2];
    ensures true;
}
```

```expect
fail: the clause's range of 1-byte elements reaches outside the 1-byte subobject its pointer designates
```
