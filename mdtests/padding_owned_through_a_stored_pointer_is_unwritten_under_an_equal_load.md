# Padding owned through a stored pointer is unwritten under an equal load

The clause names the struct by the pointer `t->a` holds. `u->a` is that
pointer, which no equality says of either.

```c filename=padding.c
struct s { char a; int b; };
struct t { struct s *a; };

int f(struct s *z, struct t *t, struct t *u) {
    z = u->a;
    unsigned char *w = (unsigned char *)(void *)z;
    return w[1];
}
```

```click
verifying "padding.c";
int32 f(struct s* z, struct t* t, struct t* u) {
    owns *t;
    requires u == t;
    owns t->a[0..1];
}
```

```expect
fail: undefined behavior: read of uninitialized storage
```
