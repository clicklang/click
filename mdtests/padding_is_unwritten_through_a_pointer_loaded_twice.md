# Padding is unwritten through a pointer loaded twice

`z` equals `p` because `o` and `oo` are one cell, which no clause says of `z`
and `p` themselves. `g` meets the contract with padding nobody wrote.

```c filename=padding.c
struct s { char a; int b; };

int f(struct s *p, struct s *z, struct s **o, struct s **oo) {
    unsigned char *v = (unsigned char *)(void *)z;
    return v[1];
}

int g(void) {
    struct s l;
    struct s *o[1];
    l.a = 1;
    l.b = 2;
    o[0] = &l;
    return f(&l, &l, o, o);
}
```

```click
verifying "padding.c";
int32 f(struct s* p, struct s* z, struct s** o, struct s** oo) {
    views o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    views p[0..1];
    ensures result == result;
}
int32 g() { ensures true; }
```

```expect
fail: undefined behavior: read of uninitialized storage
```
