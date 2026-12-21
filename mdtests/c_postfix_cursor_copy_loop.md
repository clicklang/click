# A postfix copy checks both bytes against both cursor slots

Each step before the increments proves separation from the whole cursor
object. The four requirements use the values from before the copy, even
when the accessed bytes depend on a symbolic loop index.

```c filename=count.c
int copy(unsigned char *dst, const unsigned char *src, int n) {
    int i = 0;
    while (i < n) {
        unsigned char *out = dst + i;
        const unsigned char *in = src + i;
        *out++ = *in++;
        i++;
    }
    return i;
}
```

```click
verifying "count.c";
int32 copy(uint8* dst, const uint8* src, int32 n) {
    requires 0 <= n;
    owns src[0..n];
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
            step() { requires separate(memory(in[0]), memory(out)) by close(); }
            step() { requires separate(memory(out[0]), memory(in)) by close(); }
            step() { requires separate(memory(in[0]), memory(in)) by close(); }
        }
    }
    step_until(function.exit);
}
```

```expect
pass
```
