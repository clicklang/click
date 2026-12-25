# A shift count narrowed from a wide sum names its goal

The unproved goal writes the count as the narrowed sum of `b` and 1, which
reads back as the same count.

```c filename=t.c
int f(int a, unsigned long b) {
    return a << (b + 1);
}
```

```click
verifying "t.c";
int32 f(int32 a, uint64 b) {
    requires b < 31;
    requires 0 <= a;
    ensures result == result;
}
```

```expect
fail: ((b + 1u64) as uint32)
```
