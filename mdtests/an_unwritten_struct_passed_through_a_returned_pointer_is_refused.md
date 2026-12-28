# An unwritten struct passed by value through a returned pointer is refused

The argument copies `v`, whose `x` was never written.

```c filename=copy.c
struct s { char tag; int x; };
struct s *same(struct s *p) {
    return p;
}
int g(struct s u) {
    int k = 0;
    if (u.x > 0) k = 1;
    if (u.x <= 0) k = k + 1;
    return k;
}
int f(void) {
    struct s v;
    v.tag = 1;
    struct s *q = same(&v);
    return g(*q);
}
```

```click
verifying "copy.c";

struct s* same(struct s* p) {
    ensures result == p;
}

int32 g(struct s u) {
    ensures result == 1;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
