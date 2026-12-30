# A pointer is not usable after a loop replaces its block

Each pass frees the block its resource owns and holds a new one in its place.
After the loop the resource owns a block that nothing shows to be the one `p`
points to, so `p` may point to a freed block.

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
    ensures 0 == 0;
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
fail: use of a pointer into a freed allocation
```
