# An abstract resource can hold a box that comes back changed

`put` moves `bx(b)` into `token(0)` and `get` takes one out again. Its hidden
pointer need not be the one `f` saw.

```c filename=t.c
struct box { int *p; };
void put(struct box *b);
void tick(void);
void get(struct box *b);
int f(struct box *b) {
    int *q = b->p;
    put(b);
    tick();
    get(b);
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

extern void put(struct box* b) { consumes bx(b); produces token(0); }
extern void tick() { owns token(0); }
extern void get(struct box* b) { consumes token(0); produces bx(b); }

int32 f(struct box* b) {
    owns bx(b);
    ensures result == 0 or result == 1;
} by {
    unfold(bx(b));
    step_until(statement(1).entry);
    fold(bx(b));
    step();
    step();
    step();
    unfold(bx(b));
    step_until(function.exit);
    fold(bx(b));
}
```

```expect
fail: use of a pointer into a freed allocation
```
