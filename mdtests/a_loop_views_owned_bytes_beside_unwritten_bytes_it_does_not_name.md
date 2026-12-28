# A loop views owned bytes beside unwritten bytes it does not name

```c filename=t.c
int f(unsigned char *z, unsigned char *q, unsigned char **pp, unsigned char **qq, int n) {
    int i = 0;
    int s = 0;
    while (i < n) {
        s = q[i];
        i = i + 1;
    }
    int r = q[0];
    return 0;
}
```

```click
verifying "t.c";

int32 f(uint8* z, uint8* q, uint8** pp, uint8** qq, int32 n) {
    requires 0 <= n and n <= 100;
    owns uninitialized(z[0..4]);
    owns q[0..n + 1];
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        views q[0..n + 1];
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
