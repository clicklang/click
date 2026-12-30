# A call may not write a constant local under an equal name

`r` is only known to equal `&k`. The call owns what `r` points to, which is `k`.

```c filename=t.c
int *same(int *q) {
    return q;
}

void set(int *q) {
    *q = 0;
}

void f(void) {
    const int k = 1;
    int *r = same((int *)&k);
    set(r);
}
```

```click
verifying "t.c";
int32* same(int32* q) { ensures result == q; }
void set(int32* q) { owns q[0..1]; }
void f() { ensures 0 == 0; }
```

```expect
fail: mutable footprint covers read-only storage
```
