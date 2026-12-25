# Bytes unwritten under an equal name are not copied into a struct

`d` is held with every field written, and `r` is only another name for the
unwritten bytes at `s`. The copy leaves `d->x` as unwritten as they are.

```c filename=copied_unwritten.c
typedef unsigned long size_t;

void *memcpy(void *destination, const void *source, size_t count);

struct pair {
    char c;
    int x;
};

int f(struct pair *d, unsigned char *s, unsigned char *r) {
    memcpy(d, s, sizeof(struct pair));
    return d->x;
}
```

```click
verifying "copied_unwritten.c";

int32 f(struct pair* d, uint8* s, uint8* r) {
    requires s == r;
    owns *d;
    owns uninitialized(r[0..8]);
    ensures 0 == 0;
}
```

```expect
fail: representation copy
```
