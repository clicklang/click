# A pointer stays usable after a loop that keeps its block on its way out

The contract of `rep` and the invariant say that the cell keeps its pointer.

```c filename=t.c
struct o { int *p; };
void rep(struct o *b);
int f(struct o *b, int k) {
    int i = 0;
    int *x = b->p;
    while (i < k) {
        if (i == 2) { rep(b); break; }
        i = i + 1;
    }
    return x == 0;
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
    ensures o->p == old(o->p);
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
        invariant b->p == old(b->p);
        owns hb: held(b);
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
