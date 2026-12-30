# A pointer an `or` may mean is not used after a loop

The box says that `b->p` is the hidden block or null. `look` may free that block,
so `x` may be freed after the loop.

```c filename=t.c
struct box { int *p; };
void look(struct box *b);
int f(struct box *b, int n) {
    int *x = b->p;
    int i = 0;
    while (i < n) {
        look(b);
        i = i + 1;
    }
    return x == 0;
}
```

```click
verifying "t.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q or b->p == 0;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
}

extern void look(struct box* b) {
    owns bx(b);
}

int32 f(struct box* b, int32 n) {
    owns bx(b);
    requires 0 <= n;
} by {
    unfold(bx(b));
    step();
    step();
    fold(bx(b));
    step();
    step();
    loop {
        owns bx(b);
        invariant 0 <= i and i <= n;
        decreases n - i;
        maintain by {
            step_until(loop.back_edge);
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
