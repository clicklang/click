# An unwritten array member copied through a returned pointer is refused

Every element of `v.e` but one was written.

```c filename=copy.c
struct a { int e[3]; };
struct a *same(struct a *p) {
    return p;
}
int f(void) {
    struct a v;
    struct a u;
    struct a *q = same(&v);
    v.e[0] = 1;
    q->e[2] = 1;
    u = *q;
    return u.e[0];
}
```

```click
verifying "copy.c";

struct a* same(struct a* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
