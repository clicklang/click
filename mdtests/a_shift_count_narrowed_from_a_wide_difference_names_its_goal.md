# A shift count narrowed from a wide difference names its goal

As for a sum: the unproved goal narrows the whole difference.

```c filename=t.c
int f(int a, unsigned long b) {
    return a << (b - 1);
}
```

```click
verifying "t.c";
int32 f(int32 a, uint64 b) {
    requires 1 <= b and b < 31;
    requires 0 <= a;
    ensures result == result;
}
```

```expect
fail: ((b - 1u64) as uint32)
```
