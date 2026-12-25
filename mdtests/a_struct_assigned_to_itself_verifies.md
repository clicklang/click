# A struct assigned to itself verifies

C11 6.5.16.1p3 allows an exact overlap.

```c filename=copy.c
struct s { int a; int b; };
void f(struct s *p) {
    *p = *p;
}
```

```click
verifying "copy.c";

void f(struct s* p) {
    owns *p;
    ensures p->a == old(p->a);
    ensures p->b == old(p->b);
}
```

```expect
pass
```
