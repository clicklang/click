# A null pointer stays usable after a call takes a resource that owns nothing

`box(x)` owns a block only if `x` is not null, and here it is.

```c filename=t.c
void drop(int *x);
int f(int *x) {
    drop(x);
    return x == 0;
}
```
```click
verifying "t.c";
resource box(x: int32*) { if x != 0 { owns allocation(x, 4); owns x[0..1]; } }
extern void drop(int32* x) { consumes box(x); }
int32 f(int32* x) {
    consumes box(x);
    requires x == 0;
    ensures 0 == 0;
}
```
```expect
pass
```
