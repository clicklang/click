# A call is given units that own part of a block when nothing is kept

Each unit hides an eight-byte block and owns four bytes of it. The caller keeps
nothing that could be the other half.

```c filename=units.c
void take(int *x);
int f(int *x) {
    take(x);
    return 0;
}
```

```click
verifying "units.c";

resource part(x: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 8);
    owns q[0..1];
}

extern void take(int32* x) { consumes 2 of part(x); }

int32 f(int32* x) {
    consumes 2 of part(x);
    ensures 0 == 0;
}
```

```expect
pass
```
