# A call may not free an array given in two resources with a gap

`drop` takes the allocation, its cells before `len` and its cells after `len`,
but not `d[len]`. The caller could still hold that cell under another name, so
the memory it keeps is not shown to be outside the block.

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
    fact 0 <= len;
    fact len <= 900;
    owns d[len + 1..cap];
}

extern void drop(int32* d, int32 len, int32 cap) {
    requires 0 <= len and len <= 900;
    consumes contents: lo(d, len, cap);
    consumes rest: hi(d, len, cap);
}

int32 f(int32* z, int32* d, int32 len, int32 cap) {
    requires 0 <= len and len <= 900;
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
fail: resource would remain usable after its allocation is freed
```
