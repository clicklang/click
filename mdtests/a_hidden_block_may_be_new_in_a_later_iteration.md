# A block a resource hides may be new in a later iteration

An earlier iteration can have put a new block in `bx(b)`, and `q` may have been kept from the old one.

```c filename=t.c
struct box { int *p; };
void empty(struct box *b);
void fill(struct box *b);
int f(struct box *b, int *q, int n) {
    int d = 0;
    while (n > 0) {
        d = q == b->p;
        empty(b);
        fill(b);
        n = n - 1;
    }
    return d;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void empty(struct box* b) {
    consumes bx(b);
    produces b->p;
}
extern void fill(struct box* b) {
    consumes b->p;
    produces bx(b);
}

int32 f(struct box* b, int32* q, int32 n) {
    requires n >= 0;
    owns bx(b);
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant n >= 0;
        invariant d == 0 or d == 1;
        owns bx(b);
        decreases n;
        initialize by close();
        maintain by {
            unfold(bx(b));
            step();
            fold(bx(b));
            close();
        }
    }
    step_until(function.exit);
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
