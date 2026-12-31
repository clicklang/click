# A saved field is unusable after its hidden block is freed

The hidden block is the one the field points at, which `t` still holds.

```c filename=t.c
struct s { int *d; };
void ec(struct s *h);
int f(struct s *h) {
    int c = 0;
    int *t = h->d;
    ec(h);
    c = t == 0;
    return c;
}
```

```click
verifying "t.c";

resource full(h: struct s*) {
    owns *h;
    let q: int32* where h->d == q;
    owns allocation(q, 4);
    owns q[0..1];
}

resource empty(h: struct s*) {
    owns *h;
}

extern void ec(struct s* h) {
    consumes full(h);
    produces empty(h);
}

int32 f(struct s* h) {
    consumes full(h);
    produces empty(h);
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
