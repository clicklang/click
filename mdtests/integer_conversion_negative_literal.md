# A failed exact conversion reports the required range

```click
theorem invalid() {
    ensures to_uint8(-1) == 255;
}
```

```expect
fail: exact conversion to `uint8` requires an Integer from 0 through 255
```
