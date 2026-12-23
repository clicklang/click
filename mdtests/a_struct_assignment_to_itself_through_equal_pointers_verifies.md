# A struct assignment to itself through equal pointers verifies

An object may be assigned to itself (C11 6.5.16.1p3), so a stated equality of
the two pointers settles the assignment, alone or as one case of two.

```c filename=copy.c
struct s { int a; int b; char c; };
void equal(struct s *p, struct s *q) {
    *p = *q;
}
void equal_or_apart(struct s *p, struct s *q) {
    *p = *q;
}
```

```click
verifying "copy.c";

void equal(struct s* p, struct s* q) {
    requires p == q;
    owns p[0..1];
    ensures p->a == old(q->a);
}

void equal_or_apart(struct s* p, struct s* q) {
    requires p == q or separate(memory(*p), memory(*q));
    owns *p;
    views *q;
    ensures p->a == old(q->a);
}
```

```expect
pass
```
