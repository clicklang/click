# A shift count chosen by a condition is the small one

With `b` zero the count is `c`, whatever `a` is.

```c filename=t.c
int f(unsigned a, long b, unsigned short c) {
    return (a ? 1 : 2) >> (b ? a : c);
}
```

```click
verifying "t.c";
int32 f(uint32 a, int64 b, uint16 c) {
    requires a == 3107472670;
    requires b == 0;
    requires c == 0;
    ensures result == 1;
}
```

```expect
pass
```
