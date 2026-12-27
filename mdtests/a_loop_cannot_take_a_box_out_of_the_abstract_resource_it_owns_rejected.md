# A loop cannot take a box out of the abstract resource it owns

`swap_in` may give `bx(b)` back around another pointer. The loop declares only `token(0)`, so its body cannot
put one in place of the `bx(b)` that `f` holds outside it.

```c filename=t.c
struct box { int *p; };
void swap_in(struct box *b);
int f(struct box *b) {
    int *q = b->p;
    for (int i = 0; i < 2; i++) { swap_in(b); }
    return q == b->p;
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
abstract resource token(n: int32);

extern void swap_in(struct box* b) { owns token(0); owns bx(b); }

int32 f(struct box* b) {
    owns bx(b);
    owns token(0);
    ensures 0 == 0;
} by {
    unfold(bx(b));
    step_until(loop(0).entry);
    fold(bx(b));
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
        owns token(0);
    }
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
}
```

```expect
fail: missing resource
```
