# A returned pointer to an unwritten local is not an initialized argument

`g` views both elements, and only the first was written.

```c filename=t.c
int *same(int *p) {
    return p;
}
int g(int *q) {
    int r = q[1];
    int k = 0;
    if (r < 1000) k = k + 1;
    if (r >= 1000) k = k + 1;
    return k;
}
int f(void) {
    int a[2];
    a[0] = 1;
    int *q = same(a);
    return g(q);
}
```

```click
verifying "t.c";

int32* same(int32* p) {
    ensures result == p;
}

int32 g(int32* q) {
    views q[0..2];
    ensures result == 1;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: the caller has not initialized every byte of it
```
