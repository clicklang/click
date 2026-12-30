# A pointer is not usable in the pass after one that replaced its block

Each pass reads `r`, then frees the block the loop holds for `d` and holds a new one.
`r` points to the first of those blocks, so the second pass would read a freed
pointer.

```c filename=t.c
int *mk(void);
void drop(int *n);
int f(int *r, int k) {
    int *d = r;
    int u = 0;
    while (k > 0) {
        u = r == 0;
        drop(d);
        d = mk();
        k = k - 1;
    }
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

int32 f(int32* r, int32 k) {
    consumes x: blk(r);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k;
        owns x: blk(d);
        maintain by { step_until(loop.back_edge); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: the next pass of the loop may read the local `r`
```
