# A call frees an array held around a spare slot

`drop` takes a resource that owns the array in three parts: the contents, the
next slot, and the rest. The bound is stated as a sum, `len + 1 <= cap`, and
each held part runs forward, so the parts meet and are together the whole
block. The cell the caller keeps is outside it.

```c filename=t.c
void drop(int *d, int len, int cap);
int f(int *z, int *d, int len, int cap) {
    drop(d, len, cap);
    return z[0] == 0;
}
```

```click
verifying "t.c";

resource buf(d: int32*, len: int32, cap: int32) {
    field v: int32;
    owns allocation(d, cap * 4);
    owns d[0..len];
    owns d[len];
    owns d[len + 1..cap];
}

extern void drop(int32* d, int32 len, int32 cap) {
    requires 1 <= cap and cap <= 1000;
    requires 0 <= len and len <= 900;
    requires len + 1 <= cap;
    consumes gone: buf(d, len, cap);
}

int32 f(int32* z, int32* d, int32 len, int32 cap) {
    requires 1 <= cap and cap <= 1000;
    requires 0 <= len and len <= 900;
    requires len + 1 <= cap;
    owns z[0];
    consumes gone: buf(d, len, cap);
    ensures 0 == 0;
} by {
    step(drop, { gone: gone });
    step_until(function.exit);
    close();
}
```

```expect
pass
```
