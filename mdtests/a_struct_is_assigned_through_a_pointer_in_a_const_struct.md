# A struct is assigned through a pointer in a const struct

`const` on `*h` makes the pointer `h->q` constant, not the struct it points
to. The same holds for a constant pointer `p`.

```c filename=assign.c
struct r { int a; int b; };
struct h { struct r *q; };

void through_member(const struct h *h, const struct r *s) {
    *(h->q) = *s;
}

void through_parameter(struct r *const p, const struct r *s) {
    *p = *s;
}
```

```click
verifying "assign.c";
void through_member(const struct h* h, const struct r* s) {
    views h[0..1];
    owns (h->q)[0..1];
    views s[0..1];
    ensures h->q->a == s->a;
    ensures h->q->b == s->b;
}
void through_parameter(struct r* p, const struct r* s) {
    owns p[0..1];
    views s[0..1];
    ensures p->a == s->a;
}
```

```expect
pass
```
