# Two indices whose sum wraps do not name the first element

`INT_MIN + INT_MIN` is zero in a 32-bit word, but the two displacements put `q`
`2^32` elements below `p`, outside `p[0..1]`.

```c filename=t.c
void f(int *p, int *q, int i, int j) {
    *q = 2;
}
```

```click
verifying "t.c";
void f(int32 *p, int32 *q, int32 i, int32 j) {
    owns p[0..1];
    requires q == (p + i) + j;
    requires i == -2147483648;
    requires j == -2147483648;
    ensures true;
}
```

```expect
fail: missing resource fact `owns q[0]`
```
