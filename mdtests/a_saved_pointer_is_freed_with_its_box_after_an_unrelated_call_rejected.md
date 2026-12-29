# A saved pointer is freed with its box after an unrelated call

`x` is the block in the box. The call to `tick` is not about the box.

```c filename=t.c
struct box { int *p; };
void end(struct box *b);
void tick(void);
int f(struct box *b, int *w, int k) {
    int *x = b->p;
    tick();
    end(b);
    return x == 0;
}
```

```click
verifying "t.c";

resource held_box(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

extern void end(struct box* b) { consumes held_box(b); produces b->p; }
abstract resource clock();
extern void tick() { owns clock(); }

int32 f(struct box* b, int32* w, int32 k) {
    consumes held_box(b);
    produces b->p;
    owns clock();
    ensures 0 == 0;
} by {
    unfold(held_box(b));
    step();
    step();
    fold(held_box(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
