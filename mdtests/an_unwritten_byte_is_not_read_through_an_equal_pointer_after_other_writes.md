# An unwritten byte is not read through an equal pointer after other writes

`q->a` and `q->c` are written and `q->b` is not.

```c filename=t.c
struct s { unsigned char a; unsigned char b; int c; };
int f(struct s *p, struct s *q) {
    q->a = 1;
    q->c = 2;
    int r = q->b;
    return r < 128 || r >= 128;
}
```

```click
verifying "t.c";

int32 f(struct s* p, struct s* q) {
    requires p == q;
    owns uninitialized(p[0..1]);
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
