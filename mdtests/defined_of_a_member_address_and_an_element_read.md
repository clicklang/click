# `defined(...)` of a member address and of an element read

Refusing `defined(&p[i])` leaves a member's address and an element's read:
`defined(p[i])` claims the read, which the bounds of `i` prove.

```c filename=run.c
struct S { int b; int c; };
int member(struct S *s) { int *r = &s->c; return 0; }
int read(int *p, int i) { return p[i]; }
```

```click
verifying "run.c";

int32 member(struct S* s) {
    requires defined(&s->c);
    ensures result == 0;
}

int32 read(int32* p, int32 i) {
    views p[0..4];
    requires 0 <= i and i < 4;
    ensures defined(p[i]);
} by {
    step_until(function.exit);
    instantiate(forall (k: int32) { 0 <= k and k < 4 implies defined(p[k]) }, i);
    close();
}
```

```expect
pass
```
