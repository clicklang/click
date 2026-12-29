# A kept owner without the allocation may be inside the freed block

`part` owns the second field and does not hold its allocation. `pair_at` owns
only the first field, so both can describe one block, which the call frees.

```c filename=t.c
struct pair { int a; int b; };
void drop(struct pair *x);
int f(struct pair *p, struct pair *q) {
    drop(q);
    return p->b;
}
```

```click
verifying "t.c";
resource pair_at(p: struct pair*) {
    field v: int32;
    owns allocation(p, sizeof(struct pair));
    owns p->a;
}
resource part(p: struct pair*) {
    field v: int32;
    owns p->b;
    fact p->b == v;
}
extern void drop(struct pair* x) { consumes gone: pair_at(x); }
int32 f(struct pair* p, struct pair* q) {
    owns kept: part(p);
    consumes gone: pair_at(q);
    ensures 0 == 0;
} by {
    step(drop, { gone: gone });
    step();
    close();
}
```

```expect
fail: resource would remain usable after its allocation is freed
```
