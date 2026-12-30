# A loop may replace a block on its way out

The pass that replaces the block leaves the loop. No other way out frees one, but the block
may have been freed after the loop, and the box holds the new one.

```c filename=t.c
struct o { int *p; };
void rep(struct o *b);
int f(struct o *b, int k) {
    int i = 0;
    while (i < k) {
        if (i == 2) { rep(b); break; }
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";
resource held(o: struct o*) {
    field q: int32*;
    owns *o;
    owns *(o->p);
    owns allocation(o->p, 4);
    fact o->p == q;
}
extern void rep(struct o* o) {
    consumes h: held(o);
    produces g: held(o);
}
int32 f(struct o* b, int32 k) {
    owns hb: held(b);
    requires 0 <= k;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k - i;
        invariant 0 <= i;
        invariant i <= k;
        owns hb: held(b);
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
