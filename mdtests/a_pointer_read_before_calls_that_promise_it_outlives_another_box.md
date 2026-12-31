# A pointer read before calls that promise it outlives another box

`sw` may replace the block of `e`, and both calls to `keep` promise that `b->p` is
still `x`.

```c filename=t.c
struct o { int *p; int *r; int k; };
void sw(struct o *b);
void keep(struct o *b);
int f(struct o *b, struct o *e, int *w) {
    int *x = b->p;
    w[0] = 2;
    keep(b);
    sw(e);
    keep(b);
    int u = x == 0;
    return 0;
}
```

```click
verifying "t.c";

resource held(o: struct o*) {
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact o->p != 0;
}

extern void sw(struct o* b) {
    owns held(b);
}

extern void keep(struct o* b) {
    owns held(b);
    ensures b->p == old(b->p);
}

int32 f(struct o* b, struct o* e, int32* w) {
    owns held(b);
    owns held(e);
    owns w[0..1];
    ensures 0 == 0;
}
```

```expect
pass
```
