# A folded `uninitialized` clause gives no read

A folded resource lets C read the memory its plain clauses own. `make` returns
`raw(b)`, which claims nothing about `b->d[0]`, so reading it is refused.

```c filename=a_folded_uninitialized_clause_gives_no_read.c
struct box { int *d; int n; };
void make(struct box *b);
int first(struct box *b) {
    make(b);
    return b->d[0];
}
```

```click
verifying "a_folded_uninitialized_clause_gives_no_read.c";

resource raw(b: struct box*) {
    owns *b;
    owns uninitialized(b->d[0..1]);
}

extern void make(struct box* b) {
    consumes *b;
    produces raw(b);
}

int32 first(struct box* b) {
    consumes *b;
    produces raw(b);
} by {
    step();
    step();
}
```

```expect
fail: missing resource fact `views b->d[0..1]`
```
