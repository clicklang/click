# A written byte is read beside a written int

Every byte of `*p` is initialized, so the read needs no proof.

```c filename=read.c
struct s { int x; int y; };
struct s *same(struct s *p) { return p; }
int f(struct s *p, int i) {
    p->x = 1;
    unsigned char *q = (unsigned char *)(void *)p;
    int r = q[i];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
```

```click
verifying "read.c";

struct s* same(struct s* p) {
    ensures result == p;
}
int32 f(struct s* p, int32 i) {
    owns *p;
    requires i == 5;
    ensures result == 1;
}
```

```expect
pass
```
