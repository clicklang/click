# Unary `+` promotes its operand

The result of unary `+` has the promoted type of its operand
(C11 6.5.3.3p2), so `sizeof(+c)` is the size of an `int`.

```c filename=plus.c
int promoted_size(unsigned char c) { return sizeof(+c); }
int stored(unsigned char c) {
    __typeof__(+c) x = 200 + c;
    return x;
}
```

```click
verifying "plus.c";
int32 promoted_size(uint8 c) { ensures result == 4; }
int32 stored(uint8 c) { requires c == 100; ensures result == 300; }
```

```expect
pass
```
