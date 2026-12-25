# A function that writes nothing does not produce an unwritten cell

`half` takes `p[0]` written and `p[1]` unwritten and writes neither, so it
cannot produce `p[0..2]` as initialized memory.

```c filename=half_produced.c
void half(int32 *p) { return; }
int32 top(void) {
    int32 a[2];
    a[0] = 1;
    half(a);
    return a[1];
}
```

```click
verifying "half_produced.c";

void half(int32* p) {
    consumes p[0..1];
    consumes uninitialized(p[1..2]);
    produces p[0..2];
}
int32 top() {
    ensures result == result;
}
```

```expect
fail: as initialized memory, but has not initialized every byte of it
```
