# a nested resource that only views the length does not cover it

The owner of `*n` can still change it while `slice` is folded, so opening
`slice` again would give more cells than were put in.

```c filename=nested_view_length.c
void keep(int *n, int *buf) { }
```

```click
resource length(n: int32*) {
    views *n;
}

resource slice(n: int32*, buf: int32*) {
    owns length(n);
    owns buf[0..*n];
}

verifying "nested_view_length.c";

void keep(int32* n, int32* buf) {
    owns slice(n, buf);
}
```

```expect
fail: resource `slice` bound reads `*n` without a covering contained memory resource
```
