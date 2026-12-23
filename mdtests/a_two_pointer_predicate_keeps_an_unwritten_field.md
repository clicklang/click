# A predicate relates a field to its value at entry

The store writes `y`, so `x` is the same at entry and now.

```c filename=p.c
struct s { int x; int y; };
void f(struct s *p) { p->y = 2; }
```

```click
verifying "p.c";

predicate kept(a: struct s*, b: struct s*) { a->x == b->x }

void f(struct s* p) {
    owns *p;
    requires p->x == 1;
    ensures kept(old(p), p);
} by {
    step();
    step();
    have kept(old(p), p) by {
        reveal(kept(old(p), p));
        close();
    }
    close();
}
```

```expect
pass
```
