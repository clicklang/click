# Float conversion keeps its written proof obligations when the range is known

```c filename=casts.c
int32 truncate(double x) { return (int32)x; }
```

```click
verifying "casts.c";

int32 truncate(double x) {
    requires x > float64_from_bits(0xc1e0000000200000u64);
    requires x < float64_from_bits(0x41e0000000000000u64);
    ensures true;
} by {
    step() {
        requires x > float64_from_bits(0xc1e0000000200000u64) by close();
        requires x < float64_from_bits(0x41e0000000000000u64) by close();
    }
    close();
}
```

```expect
pass
```
