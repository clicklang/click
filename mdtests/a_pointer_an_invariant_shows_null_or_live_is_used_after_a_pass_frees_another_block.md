# A pointer an invariant shows null or live is used after a pass frees another block

Each pass drops the block of `c` and puts a new one in its place. `z` may be as an
earlier pass left it, and the invariant says that this is null or `g`, which the
function still owns.

```c filename=t.c
int *make(int n);
void drop(int *c);

int f(int *p, int *g, int n) {
    int *c = p;
    int *z = 0;
    int u = 0;
    int i = 0;
    while (i < n) {
        drop(c);
        u = z == 0;
        c = make(i);
        z = g;
        i = i + 1;
    }
    drop(c);
    return u;
}
```

```click
verifying "t.c";

resource block(q: int32*) {
    field value: int32;
    owns *q;
    owns allocation(q, 4);
    fact q != 0;
    fact *q == value;
}

extern int32* make(int32 n) {
    produces made: block(result);
}

extern void drop(int32* c) {
    consumes held: block(c);
}

int32 f(int32* p, int32* g, int32 n) {
    consumes held: block(p);
    owns kept: block(g);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        owns held: block(c);
        invariant z == 0 or z == g;
    }
    step(drop, { held: held });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
