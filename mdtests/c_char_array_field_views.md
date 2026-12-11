# View signed plain-char array members

```c filename=char_array_views.c
struct plain_text {
    long length;
    char bytes[1];
};

struct union_text {
    long length;
    union {
        char *heap;
        char bytes[2];
    } storage;
};

char plain_first(struct plain_text *p) {
    return p->bytes[0];
}

char union_first(struct union_text *p) {
    return p->storage.bytes[0];
}

char union_second(struct union_text *p) {
    return p->storage.bytes[1];
}
```

```click
verifying "char_array_views.c";

char plain_first(struct plain_text *p) {
    views p->bytes;
    ensures result == p->bytes[0];
}

char union_first(struct union_text *p) {
    views p->storage.bytes;
    ensures result == p->storage.bytes[0];
}

char union_second(struct union_text *p) {
    views p->storage.bytes[1..2];
    ensures result == p->storage.bytes[1];
}
```

```expect
pass
```
