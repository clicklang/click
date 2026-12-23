# A predicate reads each pointer's fields in that pointer's state

`kept(old(p), p)` compares the field at entry with the field now. The store
changed it, so the claim is false.

```c filename=p.c
struct s { int x; int y; };
void f(struct s *p) { p->x = 2; }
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
fail:could not establish `kept(old(p), p)`
```
