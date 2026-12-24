# An unwritten struct copied through a returned pointer is refused

`q` names `v`, whose `x` was never written, so the copy reads unwritten storage.
Compiled with `clang -O2`, `f` returns 0.

```c filename=copy.c
struct s { char tag; int x; };
struct s *same(struct s *p) {
    return p;
}
int f(void) {
    struct s v;
    struct s u;
    v.tag = 1;
    struct s *q = same(&v);
    u = *q;
    int k = 0;
    if (u.x > 0) k = 1;
    if (u.x <= 0) k = k + 1;
    return k;
}
```

```click
verifying "copy.c";

struct s* same(struct s* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
