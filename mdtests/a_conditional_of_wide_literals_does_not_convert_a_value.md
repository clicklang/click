# A conditional of wide literals does not convert the value it is compared with

Each branch is an unsuffixed literal above the `int64` maximum, so the
comparison is exact, as it is with the literal alone. Read as a C comparison
it converted `5` to `uint64`, where it is below `2^63`.

```c filename=five.c
long five(long x) { return 5; }
```

```click
verifying "five.c";
int64 five(int64 x) {
    ensures result < (if x == 1 { -9223372036854775808 } else { -9223372036854775808 });
}
```

```expect
fail: result < (if x == 1 { -9223372036854775808 } else { -9223372036854775808 })
```
