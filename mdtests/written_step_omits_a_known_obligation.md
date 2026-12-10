# A requires block can omit an exactly known obligation, even in checked-only mode

```c filename=cast.c
int32 convert(float x) { return (int32)x; }
```

```click checked-only
verifying "cast.c";

int32 convert(float x) {
    requires x >= float32_from_bits(0xcf000000);
    requires x < float32_from_bits(0x4f000000);
    ensures true;
} by {
    step() {
        requires x < float32_from_bits(0x4f000000) by close();
    }
    close();
}
```

```expect
pass
```
