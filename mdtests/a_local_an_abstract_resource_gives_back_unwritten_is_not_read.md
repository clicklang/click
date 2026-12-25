# A local an abstract resource gives back unwritten is not read

`tok` says nothing about whether the bytes it takes stay written, so the store
to `x` is no evidence once `x` was given to it. `back` returns the local
through its result, `uninitialized`.

```c filename=program.c
void take(int *q);
int *back(int *q);
int f(void) { int x = 1; take(&x); back(&x); return x; }
```
```click
verifying "program.c";
abstract resource tok(q: int32*);
extern void take(int32* q) { consumes q[0..1]; produces tok(q); }
extern int32* back(int32* q) { consumes tok(q); ensures result == q; produces uninitialized(result[0..1]); }
int32 f() { ensures result == result; }
```
```expect
fail: read of uninitialized storage
```
