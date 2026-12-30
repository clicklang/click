# A call may not write a constant global under an equal name

A clause that owns `k` doesn't let a call write it.

```c filename=t.c
const int k = 1;

int *same(int *q) {
    return q;
}

void set(int *q) {
    *q = 0;
}

void f(void) {
    int *r = same((int *)&k);
    set(r);
}
```

```click
verifying "t.c";
int32* same(int32* q) { ensures result == q; }
void set(int32* q) { owns q[0..1]; }
void f() { owns k; ensures 0 == 0; }
```

```expect
fail: mutable footprint covers read-only storage
```
