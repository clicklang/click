# A struct assignment needs its target's padding

An array field's clause does not reach the padding after it, and the
assignment may change that byte. `f` must own it, or its caller would keep
the byte's old value: GCC returns 9 from `h`, not the 7 claimed here.

```c filename=copy.c
struct s { unsigned char m[3]; int b; };
void f(struct s *d) {
    struct s t;
    unsigned char *q = (unsigned char *)(void *)&t;
    q[3] = 9;
    t.m[0] = 1;
    t.m[1] = 1;
    t.m[2] = 1;
    t.b = 4;
    *d = t;
}
int h(struct s *d) {
    unsigned char *p = (unsigned char *)(void *)d;
    p[3] = 7;
    f(d);
    return p[3];
}
```

```click
verifying "copy.c";
void f(struct s* d) {
    owns d->m;
    owns d->b;
    ensures d->b == 4;
}
int32 h(struct s* d) {
    owns d[0..1];
    ensures result == 7;
}
```

```expect
fail: missing resource fact `owns ((char *)d)[3]`
```
