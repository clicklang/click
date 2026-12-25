# A loop owning part of unwritten bytes does not read them

```c filename=t.c
int f(unsigned char *z, unsigned char *q, unsigned char **pp, unsigned char **qq, int n) {
    int i = 0;
    int s = 0;
    while (i < n) {
        s = q[3];
        i = i + 1;
    }
    int r = 0;
    return 0;
}
```

```click
verifying "t.c";

int32 f(uint8* z, uint8* q, uint8** pp, uint8** qq, int32 n) {
    requires 0 <= n and n <= 100;
    requires pp[0] == z;
    requires qq == pp;
    owns pp[0..1];
    owns uninitialized(z[0..4]);
    requires q == qq[0];
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        owns q[2..4];
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
