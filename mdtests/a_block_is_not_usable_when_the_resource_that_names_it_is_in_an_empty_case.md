# A block is not usable when the resource that names it is in an empty case

`renew` returns `maybe(p)`, which could hold the block, but says that it is in the
case that owns nothing.

```c filename=t.c
int *renew(int *p);
int *f(int *p, int *was_null) {
    int *n = renew(p);
    *was_null = p == 0;
    return n;
}
```

```click
verifying "t.c";
spec enum Kept { No, Yes }
resource maybe(p: int32*) {
    field kept: Kept;
    match kept {
        Kept::No => { fact 0 == 0; },
        Kept::Yes => { owns p[0..1]; owns allocation(p, 4); },
    }
}
extern int32* renew(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    produces m: maybe(p);
    produces result[0..1];
    produces allocation(result, 4);
    ensures m.kept == Kept::No;
}
int32* f(int32* p, int32* was_null) {
    owns *was_null;
    consumes p[0..1];
    consumes allocation(p, 4);
    produces m: maybe(p);
    produces result[0..1];
    produces allocation(result, 4);
}
```

```expect
fail: use of a pointer into a freed allocation
```
