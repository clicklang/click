# Unfolding through an equal pointer keeps an unwritten field unwritten

Only `p->a` was written. Unfolding `rec(z)` names both fields, and `z->b` is
still unwritten.

```c filename=t.c
struct s { int a; int b; };
int f(struct s *p, struct s *z) { p->a = 1; return z->b; }
```

```click
resource rec(q: struct s*) { owns uninitialized(*q); }
verifying "t.c";
int32 f(struct s* p, struct s* z) {
    owns uninitialized(p[0..1]);
    requires z == p;
    ensures result == result;
} by {
    step();
    fold(rec(z));
    unfold(rec(z));
}
```

```expect
fail: read of uninitialized storage
```
