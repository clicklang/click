# An unwritten local read through a returned pointer is refused

`q` equals `a`, whose elements were never written. Clang gives 0 from `-O1`.

```c filename=t.c
int *same(int *p) {
    return p;
}
int f(void) {
    int a[2];
    int *q = same(a);
    int r = q[1];
    int k = 0;
    if (r < 1000) k = k + 1;
    if (r >= 1000) k = k + 1;
    return k;
}
```

```click
verifying "t.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
