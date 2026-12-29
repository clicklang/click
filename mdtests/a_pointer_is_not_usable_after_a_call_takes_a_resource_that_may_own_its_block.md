# A pointer is not usable after a call takes a resource that may own its block

`box(x, k)` owns the block at `x` if `k` is not 0, and nothing says that `k` is 0,
so `drop` may have freed it.

```c filename=t.c
void drop(int *x, int k);
int f(int *x, int k) {
    drop(x, k);
    return x == 0;
}
```
```click
verifying "t.c";
resource box(x: int32*, k: int32) { if k != 0 { owns allocation(x, 4); owns x[0..1]; } }
extern void drop(int32* x, int32 k) { consumes box(x, k); }
int32 f(int32* x, int32 k) {
    consumes box(x, k);
    ensures 0 == 0;
}
```
```expect
fail: use of a pointer into a freed allocation
```
