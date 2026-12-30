# A pointer stays usable after a loop that frees other blocks

Each pass frees a block of its own. The invariant says that the resource held
after the loop still owns the block `p` points to.

```c filename=t.c
int *mk(void);
void drop(int *n);
int f(int *p, int k) {
    int *c = p;
    while (k > 0) {
        int *t = mk();
        drop(t);
        c = p;
        k = k - 1;
    }
    k = p == 0;
    drop(c);
    return k;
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
    step();
    step();
    loop {
        decreases k;
        owns w: blk(c);
        invariant c == p;
        initialize by close();
        maintain by {
            step();
            let { h: made } = step(mk, {});
            step();
            step(drop, { h: made });
            step();
            step();
            close();
        }
    }
    step();
    step(drop, { h: w });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
