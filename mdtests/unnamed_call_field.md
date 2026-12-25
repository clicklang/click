# A caller must name the returned resource to prove a requirement on its field

```c filename=counter.c
void bind(int *p);
void check(int *p);

void named(int *p) {
    bind(p);
    check(p);
}

void use(int *p) {
    bind(p);
    check(p);
}
```

```click
verifying "counter.c";

abstract resource Counter(p: int32*) {
    field count: int32;
}

extern void bind(int32* p) {
    consumes p[0..1];
    produces c: Counter(p);
    ensures c.count == old(*p);
}

extern void check(int32* p) {
    consumes c: Counter(p);
    requires c.count < 100;
}

void named(int32* p) {
    consumes p[0..1];
    requires *p == 0;
} by {
    let { c: saved } = step(bind);
}

void use(int32* p) {
    consumes p[0..1];
    requires *p == 0;
}
```

```expect
fail: reads the unnamed resource supplied for `c`
```
