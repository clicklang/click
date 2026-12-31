# A call writes a witness block apart from a live view

`f` owns `bx(b)` beside the views of `y`, so neither the memory nor the block that
`bx(b)` hides is in what it views, whichever pointer the last call left there.

```c filename=twice.c
struct box { int *p; int k; };
void g(struct box *b);
int f(struct box *b, int *y) {
    g(b);
    g(b);
    return *y;
}
```

```click
verifying "twice.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns *b;
    owns allocation(q, 4);
    owns q[0..1];
}

extern void g(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b, int32* y) {
    owns bx(b);
    views *y;
    ensures result == *y;
}
```

```expect
pass
```
