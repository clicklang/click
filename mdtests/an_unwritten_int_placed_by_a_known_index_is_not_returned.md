# An unwritten int placed by a known index is not returned

`r` is `q + i`, and `i` is 1, so nothing wrote `q[1]`. `g` would read it.

```c filename=t.c
void f(int *q, int *r, int i) {
}
int g(void) {
    int a[2];
    a[0] = 3;
    f(a, a + 1, 1);
    return a[1];
}
```

```click
verifying "t.c";
void f(int32* q, int32* r, int32 i) {
    consumes q[0..1];
    consumes uninitialized(r[0..1]);
    requires i == 1;
    requires r == q + i;
    produces q[0..2];
}
int32 g() { ensures result == result; }
```

```expect
fail: has not initialized every byte of it
```
