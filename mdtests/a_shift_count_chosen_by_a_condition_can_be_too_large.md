# A shift count chosen by a condition can be too large

With `b` nonzero the count is `a`, far past 31.

```c filename=t.c
int f(unsigned a, long b, unsigned short c) {
    return (a ? 1 : 2) >> (b ? a : c);
}
```

```click
verifying "t.c";
int32 f(uint32 a, int64 b, uint16 c) {
    requires a == 3107472670;
    requires c == 0;
    ensures result == result;
}
```

```expect
fail: invalid shift
```
