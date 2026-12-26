# Padding owned through an indexed pointer starts unwritten

`k < 2` is what lets the clause read `o[k]`, so its struct has no place until
the facts of the entry are known. The caller writes the fields alone.

```c filename=padding.c
struct s { char a; int b; };

int f(struct s **o, unsigned long k) {
    unsigned char *w = (unsigned char *)(void *)o[k];
    return w[1];
}

int g(struct s *v, struct s **o) {
    v->a = 1;
    v->b = 2;
    o[0] = v;
    o[1] = v;
    return f(o, 0);
}
```

```click
verifying "padding.c";
int32 f(struct s** o, uint64 k) {
    owns o[0..2];
    requires k < 2;
    owns o[k][0..1];
}
int32 g(struct s* v, struct s** o) {
    owns v[0..1];
    owns o[0..2];
}
```

```expect
fail: undefined behavior: read of uninitialized storage
```
