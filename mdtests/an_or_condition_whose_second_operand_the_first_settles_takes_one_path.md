# An `||` condition whose second operand the first settles takes one path

The twin of the case settled by type alone, with bounds on `p`: the right
operand is true wherever `x <= p` is false.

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
    requires -4 <= p and p <= 16;
    ensures result == 0 - p;
}
```

```expect
pass
```
