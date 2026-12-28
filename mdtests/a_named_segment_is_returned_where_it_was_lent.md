# A named memory segment is returned where it was lent

`owns` names the place the caller lent, read at entry. `swap` uses that place up and
points `p->q` at another one, so it does not hold what it borrowed.

```c filename=named.c
struct s { int *q; };
void eat(int *p);
void swap(struct s *p, int *r) {
    int *o = p->q;
    p->q = r;
    eat(o);
}
```

```click
verifying "named.c";

extern void eat(int32* p) {
    consumes *p;
}

void swap(struct s* p, int32* r) {
    owns p->q;
    owns cell: p->q[0..1];
    consumes r[0..1];
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `owns p->q[0..1]`
```
