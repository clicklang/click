# A block is not usable when the resource that names it owns another

`renewed(result, p)` names `p` but owns only the block at `result`, a different one.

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
resource renewed(n: int32*, p: int32*) {
    owns n[0..1];
    owns allocation(n, 4);
    fact n != p;
}
extern int32* renew(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    produces renewed(result, p);
}
int32* f(int32* p, int32* was_null) {
    owns *was_null;
    consumes p[0..1];
    consumes allocation(p, 4);
    produces renewed(result, p);
}
```

```expect
fail: use of a pointer into a freed allocation
```
