# Unary `+` does not keep a narrow type

```c filename=plus.c
int promoted_size(unsigned char c) { return sizeof(+c); }
```

```click
verifying "plus.c";
int32 promoted_size(uint8 c) { ensures result == 1; }
```

```expect
fail: left side evaluated to 4, right side evaluated to 1
```
