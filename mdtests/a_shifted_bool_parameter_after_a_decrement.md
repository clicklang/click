# A shifted `_Bool` parameter after a decrement

`--a` flips `a`, so the shifted value is 0 or 1.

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
} by {
    step();
    have a as int32 <= 1 by close();
    have 0 <= a as int32 by close();
    step();
    close();
}
```

```expect
pass
```
