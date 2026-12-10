# A conditional float cast exposes guarded bounds even when it is skipped

```c filename=guarded_cast.c
int32 convert(int32 flag, float x) { return flag ? (int32)x : 0; }
```

```click
verifying "guarded_cast.c";

int32 convert(int32 flag, float x) {
    requires flag == 0;
    ensures result == 0;
} by {
    step() {
        requires flag != 0 implies x >= float32_from_bits(0xcf000000) by close();
        requires flag != 0 implies x < float32_from_bits(0x4f000000) by close();
    }
    close();
}
```

```expect
pass
```
