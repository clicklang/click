# A struct assignment through separate pointers verifies

Owning `*q` and viewing `*p` keeps the two objects apart.

```c filename=copy.c
struct s { int a; int b; };
void f(struct s *p, struct s *q) {
    *q = *p;
}
```

```click
verifying "copy.c";

void f(struct s* p, struct s* q) {
    views *p;
    owns *q;
    ensures q->a == p->a;
    ensures q->b == p->b;
}
```

```expect
pass
```
