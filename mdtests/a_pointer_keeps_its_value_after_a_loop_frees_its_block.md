# A pointer keeps its value after a loop frees its block

The first pass frees the block at `p`. The loop does not assign `p`, which is still not null after it.

```c filename=t.c
int *mk(void);
void drop(int *n);
int f(int *p, int k) {
    int *c = p;
    k = 0;
    while (k < 1) {
        drop(c);
        c = mk();
        k = k + 1;
    }
    drop(c);
    return p == 0;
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
    requires p != 0;
    ensures result == 0;
} by {
    step();
    step();
    step();
    loop {
        decreases 1 - k;
        invariant 0 <= k and k <= 1;
        owns w: blk(c);
        initialize by close();
        maintain by { step(); step(); step(); close(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
