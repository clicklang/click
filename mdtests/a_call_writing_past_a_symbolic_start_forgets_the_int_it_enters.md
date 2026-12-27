# A call that writes past a symbolic start forgets the int it enters

The callee owns the bytes `p[n..m]`. A start after the address of `p[0]` still
leaves room for them inside `p[0]`: with `n == 1` the write changes it.

```c filename=symbolic_start.c
void wr(unsigned char *q, int n, int m) { q[n] = 9; }
void f(int *p, int n, int m) {
    p[0] = 5;
    wr((unsigned char *)(void *)p, n, m);
}
```

```click
verifying "symbolic_start.c";

void wr(uint8* q, int32 n, int32 m) {
    requires 0 <= n;
    requires n < m;
    owns q[n..m];
}

void f(int32* p, int32 n, int32 m) {
    requires 1 <= n;
    requires n < m;
    requires m <= 32;
    owns p[0..8];
    ensures p[0] == 5;
}
```

```expect
fail: `ensures p[0] == 5` failed
```
