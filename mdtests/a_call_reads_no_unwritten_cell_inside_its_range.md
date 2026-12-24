# A range whose first cell is written is not an initialized range

`middle` holds `p[0]` written and `p[1]` unwritten. `second` views both as
initialized and reads `p[1]`, so the call is refused; checking the first cell
alone let `top` branch on a value nothing had written.

```c filename=half_written.c
int32 second(int32 *p) { return p[1]; }
int32 middle(int32 *p) { return second(p); }
int32 top(void) {
    int32 a[2];
    a[0] = 1;
    if (middle(a) == 7) { return 1; }
    return 0;
}
```

```click
verifying "half_written.c";

int32 second(int32* p) {
    views p[0..2];
    ensures result == p[1];
}
int32 middle(int32* p) {
    owns p[0..1];
    owns uninitialized(p[1..2]);
    ensures result == result;
}
int32 top() {
    ensures result == 0 or result == 1;
}
```

```expect
fail: holds its range as initialized, but the caller has not initialized every byte of it
```
