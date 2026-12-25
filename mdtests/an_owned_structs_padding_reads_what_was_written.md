# A store to an owned struct's padding makes it readable

The padding byte is unwritten until the store. A store to a field leaves it so,
and does not make the field's own bytes unreadable.

```c filename=padding.c
struct record { char c; int x; };

int f(struct record *s) {
    unsigned char *p = (unsigned char *)(void *)s;
    s->x = 3;
    p[1] = 7;
    return p[1];
}
```

```click
verifying "padding.c";
int32 f(struct record* s) {
    owns *s;
    ensures result == 7;
    ensures s->x == 3;
}
```

```expect
pass
```
