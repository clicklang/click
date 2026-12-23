# a nested resource that owns the length only sometimes does not cover it

When `buf` is not null, `length(n, buf)` owns nothing and another owner can
change `*n` while `slice` is folded. The same holds for a nested range that may
be empty.

```c filename=nested_guard_length.c
void keep(int *n, int *buf) { }
```

```click
resource length(n: int32*, buf: int32*) {
    if buf == 0 {
        owns *n;
    }
}

resource slice(n: int32*, buf: int32*) {
    owns length(n, buf);
    owns buf[0..*n];
}

verifying "nested_guard_length.c";

void keep(int32* n, int32* buf) {
    owns slice(n, buf);
}
```

```expect
fail: resource `slice` bound reads `*n` without a covering contained memory resource
```
