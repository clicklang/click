# An `||` operand settled by its type takes one path

`p` is a `signed char`, so `x` is at most 128 and `x < 65535` holds with no
assumption about `p`. The right operand has only the true outcome.

```c filename=settled.c
int settled(signed char p) {
    int x = -p;
    if (x <= p || x < 65535)
        return x;
    return 0;
}
```

```click
verifying "settled.c";
int32 settled(int8 p) {
    ensures result == 0 - p;
}
```

```expect
pass
```
