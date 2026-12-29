# A call frees an array given in two resources

`lo` owns the allocation and the array's contents, and `hi` owns the rest of
its cells. Each has a field, so each is a named instance. `drop` takes both, so
together it is given the whole block, and the cell the caller keeps is outside
it.

```c filename=t.c
void drop(int *d, int len, int cap);
int f(int *z, int *d, int len, int cap) {
    drop(d, len, cap);
    return z[0] == 0;
}
```

```click
verifying "t.c";

resource lo(d: int32*, len: int32, cap: int32) {
    field v: int32;
    fact 1 <= cap;
    fact cap <= 1000;
    owns allocation(d, cap * 4);
    owns d[0..len];
}

resource hi(d: int32*, len: int32, cap: int32) {
    field v: int32;
    owns d[len..cap];
}

extern void drop(int32* d, int32 len, int32 cap) {
    consumes contents: lo(d, len, cap);
    consumes rest: hi(d, len, cap);
}

int32 f(int32* z, int32* d, int32 len, int32 cap) {
    owns z[0];
    consumes contents: lo(d, len, cap);
    consumes rest: hi(d, len, cap);
    ensures 0 == 0;
} by {
    step(drop, { contents: contents, rest: rest });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
