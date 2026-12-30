# A pointer stays usable after a call takes a resource that owns nothing

`box(x, k)` owns the block at `x` only if `k` is not 0. Here `k` is 0, so `drop`
had no block to free.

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
    requires k == 0;
    ensures 0 == 0;
}
```
```expect
pass
```
