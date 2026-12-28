# A local lent through a returned pointer is unwritten under a stored one

`h[0]` holds `p` and `q` equals it. The call takes and returns the bytes
unwritten under `q`; reading them through `h[0]` reads what nobody wrote.

```c filename=same.c
void nop(int *d) { }
int *same(int *q) { return q; }
int f(void) {
    int p[2];
    int *h[1];
    h[0] = p;
    int *q = same(p);
    nop(q);
    return h[0][1];
}
```

```click
verifying "same.c";
void nop(int32* d) { owns uninitialized(d[0..2]); }
int32* same(int32* q) { ensures result == q; }
int32 f() { ensures result == result; }
```

```expect
fail: read of uninitialized storage
```
