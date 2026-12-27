# A nested instance opened from its owner keeps its unwritten field

`o(p)` holds `u(p)`, which holds `p->a` as unwritten. Only opening them says so
in `f`, and opening `u(p)` must not lose it.

```c filename=a.c
struct s { int a; int b; };
int f(struct s *p) { return p->a; }
```

```click
verifying "a.c";
resource u(p: struct s*) {
    field n: int32;
    owns uninitialized(p->a);
    owns p->b;
    fact p->b == n;
}
resource o(p: struct s*) {
    field m: int32;
    owns i: u(p);
    fact i.n == m;
}
int32 f(struct s* p) {
    consumes h: o(p);
    ensures result == result;
} by {
    let { i: k } = unfold(h);
    unfold(k);
    step();
    close();
}
```

```expect
fail: read of uninitialized storage
```
