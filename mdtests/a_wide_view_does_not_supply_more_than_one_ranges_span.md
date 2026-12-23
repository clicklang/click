# A 64-bit view does not supply more cells than one `int32` range may hold

`p` is viewed over 2,000,000,000 cells with 64-bit bounds. `rd` views them with
`int32` bounds, which hold at most 1,073,741,823 cells, and relies on that.

```c filename=block.c
int rd(int *b, int n) { return n; }
int f(int *p) { return rd(p, 2000000000); }
```

```click
verifying "block.c";
int32 rd(int32* b, int32 n) {
    views b[0..n];
    ensures result <= 1073741823;
}
int32 f(int32* p) {
    views p[0u64..2000000000u64];
    ensures result <= 1073741823;
}
```

```expect
fail: cannot supply `views p[0..2000000000]` at this call
```
