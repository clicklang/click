# A scope that moves a part does not keep it contained

The scope gives back exactly the memory it opened, so `top(p, a)` covers the
same bytes. It moved `p->d`, so `buf(p)` now reaches `z[0]`, outside `top(p, a)`.

```c filename=scope.c
struct s { int *d; int n; };
void nop(void);
void f(struct s *p, int *a, int *z) { p->d = z; nop(); }
```

```click
verifying "scope.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..1]; }
resource top(p: struct s*, a: int32*) { owns *p; owns a[0..1]; }

extern void nop() { ensures 0 == 0; }

void f(struct s* p, int32* a, int32* z) {
    owns top(p, a);
    owns z[0..1];
    requires contains(top(p, a), buf(p));
} by {
    with (top(p, a)) {
        step();
    }
    step();
    have contains(top(p, a), buf(p)) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `contains(top(p, a), buf(p))`
```
