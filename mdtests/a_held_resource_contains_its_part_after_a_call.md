# A held resource contains its part after a call

`top(p, z)` is held across the call, so nothing wrote the cells that
`buf(p)` is read from. It is still inside `top(p, z)`.

```c filename=part.c
struct s { int *d; int n; };
void nop(void);
void f(struct s *p, int *z) { nop(); }
void g(struct s *p, int *z, int *q) { *q = 1; *q = 2; }
```

```click
verifying "part.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
resource top(p: struct s*, z: int32*) { owns buf(p); owns *z; }
extern void nop() { ensures 0 == 0; }

void f(struct s* p, int32* z) {
    owns top(p, z);
} by {
    step();
    have contains(top(p, z), buf(p)) by { close(); }
    step_until(function.exit);
    close();
}

void g(struct s* p, int32* z, int32* q) {
    owns top(p, z);
    owns *q;
} by {
    step();
    step();
    have contains(top(p, z), buf(p)) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
