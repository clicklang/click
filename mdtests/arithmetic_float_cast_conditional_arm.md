# An integer cast can use the conditions of its selected arm


```c filename=arithmetic.c
int32 guarded(float x) { return x >= -10.0f && x <= 10.0f ? (int32)x : 0; }
```

```click
verifying "arithmetic.c";

int32 guarded(float x) { ensures true; } by {
    if x >= float32_from_bits(0xc1200000) {
        if x <= float32_from_bits(0x41200000) {
            step();
        } else {
            step();
        }
    } else {
        step();
    }
}
```

```expect
pass
```
