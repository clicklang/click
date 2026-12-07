# A selected cast still needs both range bounds


```c filename=arithmetic.c
int32 guarded(float x) { return x <= 10.0f ? (int32)x : 0; }
```

```click
verifying "arithmetic.c";

int32 guarded(float x) { ensures true; } by {
    if x <= float32_from_bits(0x41200000) {
        step();
    } else {
        step();
    }
}
```

```expect
fail: explicit prerequisite proof
```
