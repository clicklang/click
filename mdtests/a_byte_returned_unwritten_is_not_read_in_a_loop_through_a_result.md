# A byte returned unwritten is not read in a loop through a result

`fst` returns its argument, so `q[1]` is the byte the later call took back.

```c filename=t.c
void un(unsigned char *q) { *q = 1; }
unsigned char *fst(unsigned char *l) { return l; }
int f(unsigned char *p) {
    int i = 0;
    int s = 0;
    unsigned char *q = fst(p);
    un(p + 1);
    while (i < 2) {
        s = q[1];
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";

void un(uint8* q) {
    consumes *q;
    produces uninitialized(*q);
}
uint8* fst(uint8* l) {
    views l[0..4];
    produces view(l[0..4]);
    ensures result == l;
}
int32 f(uint8* p) {
    owns p[0..4];
    ensures result == 0;
} by {
    step_until(statement(3).entry);
    release_view(q[0..4]);
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
        views q[1..2];
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
