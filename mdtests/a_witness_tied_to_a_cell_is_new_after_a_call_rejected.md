# A witness tied to a cell is new after a call

`g` may move `b->p` to another pointer, as its contract says. The pointer that
`bx(b)` hides before the call is then not the one it hides after it, so the
contract does not contradict the body, and `f` returns.

```c filename=moved.c
struct box { int *p; int k; };
void g(struct box *b);
int f(struct box *b) { g(b); return 0; }
```

```click
verifying "moved.c";

resource bx(b: struct box*) {
    let q: int32* where b->p == q;
    owns b->p;
    owns q[0..1];
}

extern void g(struct box* b) {
    owns bx(b);
    ensures b->p != old(b->p);
}

int32 f(struct box* b) {
    owns bx(b);
    ensures 0 == 1;
}
```

```expect
fail: `ensures 0 == 1` failed
```
