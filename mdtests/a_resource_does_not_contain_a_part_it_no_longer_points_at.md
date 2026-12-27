# A resource does not contain a part it no longer points at

`top(h)` owns the buffer `*h` points at. The write points `*h` at another
buffer, so the first one is outside `top(h)` afterwards.

```c filename=moved.c
struct s { int *d; int n; };
void f(struct s **h, struct s *p, struct s *q) { *h = q; }
```

```click
verifying "moved.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
resource top(h: struct s**) { owns *h; owns buf(*h); }

void f(struct s** h, struct s* p, struct s* q) {
    owns top(h);
    consumes buf(q);
    produces buf(p);
    requires p == *h;
    requires contains(top(h), buf(p));
} by {
    unfold(top(h));
    step();
    fold(top(h));
    have contains(top(h), buf(p)) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `contains(top(h), buf(p))`
```
