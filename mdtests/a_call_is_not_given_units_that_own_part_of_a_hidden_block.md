# A call is not given units that own part of a hidden block

Each unit hides an eight-byte block and owns four bytes of it. The call may free
the block, and `x` may be its other half.

```c filename=units.c
void take(int *x);
int f(int *x) {
    take(x);
    return x[0];
}
```

```click
verifying "units.c";

resource part(x: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 8);
    owns q[0..1];
}

extern void take(int32* x) { owns 2 of part(x); }

int32 f(int32* x) {
    owns x[0..1];
    owns 2 of part(x);
    ensures 0 == 0;
}
```

```expect
fail: a unit does not own all of its allocation's memory
```
