# An `||` operand not settled by its type keeps its false outcome

`x` can be 128, so for `p == -128` both operands are false and the function
returns zero. With 65535 in place of 128 the claim is true.

```c filename=settled.c
int settled(signed char p) {
    int x = -p;
    return x <= p || x < 128;
}
```

```click
verifying "settled.c";
int32 settled(int8 p) {
    ensures result == 1;
}
```

```expect
fail: unclosed goal
```
