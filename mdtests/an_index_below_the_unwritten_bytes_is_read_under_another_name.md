# An index below the unwritten bytes is read under another name

`z` is `p`, and `k <= 1` keeps `z[k]` before the unwritten `p[2..n]`.

```c filename=t.c
int f(int *p, int n, int k, int **pp, int **qq, int *z) {
    return z[k] * 0;
}
```

```click
verifying "t.c";
int32 f(int32* p, int32 n, int32 k, int32** pp, int32** qq, int32* z) {
    requires 4 <= n and n <= 9;
    requires 0 <= k and k <= 1;
    requires qq == pp;
    requires pp[0] == p;
    requires z == qq[0];
    owns pp[0..1];
    owns p[0..2];
    owns uninitialized(p[2..n]);
    ensures result == 0;
} by {
    have z == p by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
