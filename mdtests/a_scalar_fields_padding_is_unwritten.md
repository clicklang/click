# A field clause leaves the padding after the field unwritten

`views s->c` covers the field's whole slot, and only `c` in it holds a value.

```c filename=padding.c
struct record { char c; int x; };

int f(const struct record *s) {
    const unsigned char *p = (const unsigned char *)(const void *)s;
    return p[1];
}
```

```click
verifying "padding.c";
int32 f(const struct record* s) {
    views s->c;
    views s->x;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
