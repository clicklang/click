# Unfolding through an equal pointer keeps written fields readable

Both fields were written through `p`, so `z->b` is defined after `rec(z)` is
unfolded.

```c filename=t.c
struct s { int a; int b; };
int f(struct s *p, struct s *z) { p->a = 1; p->b = 2; return z->b; }
```

```click
resource rec(q: struct s*) { owns *q; }
verifying "t.c";
int32 f(struct s* p, struct s* z) {
    owns uninitialized(p[0..1]);
    requires z == p;
    ensures result == 2;
} by {
    step();
    step();
    fold(rec(z));
    unfold(rec(z));
}
```

```expect
pass
```
