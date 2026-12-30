# A pointer a returned fact ties to a freed block is refused

`set` gives back a folded `body(q)` whose field is `p`. `drop` then frees that
block, so the pointer in `q->next` is indeterminate.

```c filename=t.c
struct s { struct s *next; long v; };
void set(struct s *q, struct s *p);
void drop(struct s *x);
int f(struct s *p, struct s *q) {
    set(q, p);
    drop(p);
    return q->next == 0;
}
```

```click
verifying "t.c";

resource body(q: struct s*) {
    field t: struct s*;
    owns q->next;
    fact q->next == t;
}

resource half(p: struct s*) {
    field w: int64;
    owns allocation(p, 16);
    owns *p;
}

extern void set(struct s* q, struct s* p) {
    consumes q->next;
    produces b: body(q);
    ensures b.t == p;
}

extern void drop(struct s* x) { consumes h: half(x); }

int32 f(struct s* p, struct s* q) {
    consumes h: half(p);
    consumes q->next;
    produces b: body(q);
    ensures 0 == 0;
} by {
    let { b: b } = step(set);
    step(drop, { h: h });
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
