# A local handed back in a resource on the result keeps no earlier value

`back` hands the local `x` back in a resource on its result, which only its `ensures`
equates with `&x`. The value `take` left in `x` is not known after `back`.

```c filename=b.c
void take(int *q);  int *back(int *q);
int f(void) { int x = 1; take(&x); int *r = back(&x); return x; }
```

```click
verifying "b.c";
abstract resource tok(q: int32*);
resource box(q: int32*) { owns *q; fact *q == 7; }
extern void take(int32* q) { consumes q[0..1]; produces tok(q); ensures *q == 5; }
extern int32* back(int32* q) { consumes tok(q); ensures result == q; produces box(result); }
int32 f() { ensures result == 5; } by { step(); step(); step(); step(); step(); step(); unfold(box(r)); step_until(function.exit); close(); }
```

```expect
fail: result == 5
```
