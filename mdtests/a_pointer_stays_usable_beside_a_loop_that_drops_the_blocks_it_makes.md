# A pointer stays usable beside a loop that drops the blocks it makes

Each pass makes a block and frees it, and never frees the block the loop holds for
`p`. So `r` is usable in every pass and after the loop, though the loop says nothing
that ties `p` to its value before the loop.

```c filename=t.c
int *mk(void);
void drop(int *n);
int f(int *p, int k) {
    int *r = p;
    int *m;
    int u = 0;
    while (k > 0) {
        u = r == 0;
        m = mk();
        drop(m);
        k = k - 1;
    }
    u = r == 0;
    drop(p);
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

int32 f(int32* p, int32 k) {
    consumes w: blk(p);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k;
        owns w: blk(p);
        maintain by {
            step();
            let { h: made } = step(mk, {});
            step();
            step(drop, { h: made });
            step_until(loop.back_edge);
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
