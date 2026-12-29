# A call frees a block beside a kept struct owned field by field

Two allocations held at once are different blocks. `kept` holds the allocation
its fields are in, so the call that frees `q` leaves `p->a` readable.

```c filename=t.c
struct pair { int a; int b; };
void drop(struct pair *x);
int f(struct pair *p, struct pair *q) {
    drop(q);
    return p->a;
}
```

```click
verifying "t.c";
resource pair_at(p: struct pair*) {
    field v: int32;
    owns allocation(p, sizeof(struct pair));
    owns p->a;
    owns p->b;
    fact p->a == v;
}
extern void drop(struct pair* x) { consumes gone: pair_at(x); }
int32 f(struct pair* p, struct pair* q) {
    owns kept: pair_at(p);
    consumes gone: pair_at(q);
    ensures 0 == 0;
} by {
    step(drop, { gone: gone });
    step();
    close();
}
```

```expect
pass
```
