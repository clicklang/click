# A shifted `_Bool` parameter after a decrement names its goal

The unproved goal reads `a` as it was passed.

```c filename=t.c
int f(_Bool a, int b) {
    --a;
    return a << b;
}
```

```click
verifying "t.c";
int32 f(bool a, int32 b) {
    requires 0 <= b and b < 8;
    ensures result == result;
}
```

```expect
fail: at(function.entry, (a as int32))
```
