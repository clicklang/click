# Two hidden blocks of one name are not at one address

`ec` frees the block at `h->d` and `gc` returns another. `c` writes both as
`q`, so taking them as one block would prove that `h->d` is unchanged.

```c filename=t.c
struct holder { int *d; };
void ec(struct holder *h);
void gc(struct holder *h);
int f(struct holder *h) {
    unsigned long a = 0;
    unsigned long b = 0;
    a = (unsigned long)h->d;
    ec(h);
    gc(h);
    b = (unsigned long)h->d;
    return a == b;
}
```

```click
verifying "t.c";

resource c(h: struct holder*) {
    let q: int32* where 0 == 0;
    owns h->d;
    owns allocation(q, 4);
    owns q[0..1];
    fact h->d == q;
}

extern void ec(struct holder* h) { consumes c(h); produces h->d; }
extern void gc(struct holder* h) { consumes h->d; produces c(h); }

int32 f(struct holder* h) {
    owns c(h);
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    unfold(c(h));
    step();
    fold(c(h));
    step();
    step();
    unfold(c(h));
    step();
    fold(c(h));
    step();
    close();
}
```

```expect
fail: returned allocation conflicts with an existing or deallocated identity
```
