# An `||` condition whose second operand the first settles keeps its value

The false twin: the condition always holds, so the function returns `x`, not
zero.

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
    ensures result == 0;
}
```

```expect
fail: unclosed goal
```
