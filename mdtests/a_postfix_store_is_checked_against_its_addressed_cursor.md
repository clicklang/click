# A postfix store names its address by the cursor before the update

`&out` is taken, so the byte stored and `out` itself must be separate. The
check is a step before the increment, where `out` still points to the byte, and
covers one byte although the literal is an `int`.

```c filename=fill.c
int fill(unsigned char *dst, int n) {
    int i = 0;
    while (i < n) {
        unsigned char *out = dst + i;
        unsigned char **cursor = &out;
        *out++ = 7;
        i++;
    }
    return i;
}
```

```click
verifying "fill.c";
int32 fill(uint8* dst, int32 n) {
    requires 0 <= n;
    owns dst[0..n];
    ensures result == n;
} by {
    step(); step();
    loop {
        invariant 0 <= i and i <= n;
        decreases n - i;
        maintain by {
            step(); step(); step(); step();
            step() { requires separate(memory(out[0]), memory(out)) by close(); }
            step(); step(); step();
        }
    }
    step_until(function.exit);
}
```

```expect
pass
```
