# Padding read through a pointer at an equal index is unwritten

`table[i]` is `table[j]`, which is `d`. Nothing has written the padding of `*d`.

```c filename=a.c
struct record { char c; int x; };
int f(struct record **table, struct record *d, int i, int j) {
    int r;
    unsigned char *p = (unsigned char *)(void *)table[i];
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
int32 f(struct record **table, struct record *d, int32 i, int32 j) {
    views table[0..4];
    owns d[0..1];
    requires 0 <= i;
    requires i < 4;
    requires i == j;
    requires table[j] == d;
}
```

```expect
fail: read of uninitialized storage
```
