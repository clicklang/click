# An unfolded range is written beside unwritten bytes at any index

Nothing says where `p[n..m]` lies, but it is owned beside `two(p)`, so the two
bytes that `two(p)` opens to are not among the unwritten ones. In `join`, the
byte `x` names is written before the fold.

```c filename=beside.c
void open_two(unsigned char *p, int n, int m) { }
void join(unsigned char *p, unsigned char *x, int i) { *x = 3; }
```

```click
verifying "beside.c";

resource two(q: uint8*) { owns q[0..2]; }

void open_two(uint8* p, int32 n, int32 m) {
    consumes two(p);
    produces p[0..2];
    consumes uninitialized(p[n..m]);
    produces uninitialized(p[n..m]);
} by {
    unfold(two(p));
    step_until(function.exit);
    close();
}

void join(uint8* p, uint8* x, int32 i) {
    requires x == p + i;
    requires i == 1;
    consumes p[0..1];
    consumes uninitialized(x[0..1]);
    produces p[0..2];
} by {
    step();
    fold(two(p));
    unfold(two(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
