# A call may not write a constant array element under an equal name

`r + i` is an element of `k`, whichever it is.

```c filename=t.c
int *same(int *q) {
    return q;
}

void set(int *q) {
    *q = 0;
}

void f(int i) {
    const int k[3] = {1, 2, 3};
    int *r = same((int *)k);
    set(r + i);
}
```

```click
verifying "t.c";
int32* same(int32* q) { ensures result == q; }
void set(int32* q) { owns q[0..1]; }
void f(int32 i) { requires 0 <= i and i < 3; ensures 0 == 0; }
```

```expect
fail: mutable footprint covers read-only storage
```
