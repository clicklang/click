# A native literal too large for `uint64` is refused

C types an unsuffixed decimal constant by its value, up to `uint64`. A larger
literal in a native comparison has no C type, so it is refused.

```c filename=two.c
int two(void) {
    return 2;
}
```

```click
verifying "two.c";

int32 two() {
    ensures result != 99999999999999999999;
}
```

```expect
fail: arbitrary Integer literal `99999999999999999999` needs Integer context
```
