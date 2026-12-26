# Padding owned through a stored pointer reads what an equal load wrote

The store and the reads name the struct `t->a` points to, each by its own
pointer.

```c filename=padding.c
struct s { char a; int b; };
struct t { struct s *a; };

int f(struct s *z, struct t *t, struct t *u) {
    z = u->a;
    unsigned char *w = (unsigned char *)(void *)z;
    w[1] = 7;
    return w[1];
}

int g(struct s *z, struct t *t, struct t *u) {
    z = u->a;
    unsigned char *w = (unsigned char *)(void *)z;
    unsigned char *v = (unsigned char *)(void *)t->a;
    w[1] = 7;
    return v[1];
}
```

```click
verifying "padding.c";
int32 f(struct s* z, struct t* t, struct t* u) {
    owns *t;
    requires u == t;
    owns t->a[0..1];
    ensures result == 7;
}
int32 g(struct s* z, struct t* t, struct t* u) {
    owns *t;
    requires u == t;
    owns t->a[0..1];
    ensures result == 7;
}
```

```expect
pass
```
