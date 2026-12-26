# Padding owned through an indexed pointer reads what was written

The function writes the padding byte before it reads it.

```c filename=padding.c
struct s { char a; int b; };

int f(struct s **o, unsigned long k) {
    unsigned char *w = (unsigned char *)(void *)o[k];
    w[1] = 7;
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
    ensures result == 7;
}
int32 g(struct s* v, struct s** o) {
    owns v[0..1];
    owns o[0..2];
}
```

```expect
pass
```
