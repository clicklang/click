# An unwritten int placed by a known index is not lent

`q + 1` is `r`, which nothing wrote.

```c filename=t.c
int g(const int *a) {
    return a[0];
}
int f(int *q, int *r, int i) {
    return g(q + 1);
}
```

```click
verifying "t.c";
int32 g(const int32* a) { views a[0..1]; }
int32 f(int32* q, int32* r, int32 i) {
    requires i == 1;
    requires r == q + i;
    owns q[0..1];
    owns uninitialized(r[0..1]);
}
```

```expect
fail: the caller has not initialized every byte
```
