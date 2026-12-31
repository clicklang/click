# An inactive body or an absent parent supplies no quantity bound

With `n == -1` and `count == 0` neither body contains any cells. Taking the
bound from either clause would prove the false postcondition.

```c filename=quantity.c
void absent(int *p, int n, int count) { }
```

```click
verifying "quantity.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*, n: int32) {
    owns n of cell(p);
    fact n == 0 or n == 1;
}
resource guarded(p: int32*, n: int32) {
    if n > 0 { owns n of cell(p); }
}

void absent(int32* p, int32 n, int32 count) {
    requires n < 0;
    owns guarded(p, n);
    owns count of bundle(p, n);
    ensures 0 <= n;
}
```

```expect
fail: `ensures 0 <= n` failed
```
