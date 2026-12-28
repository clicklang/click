# An unrelated view does not vouch for bytes a call left unwritten

```c filename=t.c
struct s { int a; int b; };
void set(struct s *p) { p->a = 1; p->b = 4; }
void cb(struct s *p);
int f(struct s *p, int *g) { set(p); cb(p); int r = p->b; int k = 0; if (r < 5) k = k + 1; if (r >= 5) k = k + 1; return k; }
```

```click
verifying "t.c";

void set(struct s* p) {
    owns uninitialized(p[0..1]);
    ensures defined(p->a);
    ensures defined(p->b);
}
extern void cb(struct s* p) {
    consumes p->b;
    produces uninitialized(p->b);
}
int32 f(struct s* p, int32* g) {
    owns uninitialized(p[0..1]);
    views g[0..1];
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
