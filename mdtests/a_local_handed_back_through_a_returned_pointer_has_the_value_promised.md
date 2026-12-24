# A local handed back through a returned pointer has the value promised

`back` hands the local `x` back through its result, and its contract gives the
value. The local reads that value after the call.

```c filename=r.c
void take(int *q);  int *back(int *q);
int f(void) { int x = 1; take(&x); back(&x); return x; }
```

```click
verifying "r.c";
abstract resource tok(q: int32*);
extern void take(int32* q) { consumes q[0..1]; produces tok(q); ensures *q == 5; }
extern int32* back(int32* q) { consumes tok(q); ensures result == q; produces result[0..1]; ensures *result == 7; }
int32 f() { ensures result == 7; }
```

```expect
pass
```
