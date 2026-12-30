# A pointer stays usable beside a loop that replaces another block

The function keeps the block at `r` beside the loop, which neither names nor touches
it. Each pass replaces only the block at `c`, so `d` is usable in every pass.

```c filename=t.c
int *mk(void);
void drop(int *n);
int f(int *p, int *r, int k) {
    int u = 0;
    int *c = p;
    int *d = r;
    while (k > 0) {
        u = d == 0;
        drop(c);
        c = mk();
        k = k - 1;
    }
    drop(c);
    drop(d);
    return u;
}
```

```click
verifying "t.c";

resource blk(q: int32*) {
    field v: int32;
    owns q[0..1];
    owns allocation(q, 4);
    fact q != 0;
}

extern int32* mk() { produces h: blk(result); }
extern void drop(int32* n) { consumes h: blk(n); }

int32 f(int32* p, int32* r, int32 k) {
    consumes w: blk(p);
    consumes x: blk(r);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k;
        owns w: blk(c);
        maintain by {
            step();
            step(drop, { h: w });
            let { h: made } = step(mk, {});
            step();
            step_until(loop.back_edge);
        }
    }
    step(drop, { h: w });
    step(drop, { h: x });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
