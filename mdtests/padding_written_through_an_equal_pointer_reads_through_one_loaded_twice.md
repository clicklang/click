# Padding written through a pointer reads through one loaded twice

The write and the read name one byte: `z` is `p`, by the cell both came from.
The fields around the padding stay readable under either name.

```c filename=padding.c
struct s { char a; int b; };

int f(struct s *p, struct s *z, struct s **o, struct s **oo) {
    unsigned char *w = (unsigned char *)(void *)p;
    unsigned char *v = (unsigned char *)(void *)z;
    w[1] = 7;
    return v[1];
}

int field(struct s *p, struct s *z, struct s **o, struct s **oo) {
    return z->b;
}
```

```click
verifying "padding.c";
int32 f(struct s* p, struct s* z, struct s** o, struct s** oo) {
    views o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    owns p[0..1];
    ensures result == result;
}
int32 field(struct s* p, struct s* z, struct s** o, struct s** oo) {
    views o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    views p[0..1];
    ensures result == p->b;
}
```

```expect
pass
```
