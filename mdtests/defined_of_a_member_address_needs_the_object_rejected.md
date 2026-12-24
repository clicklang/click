# `defined(&q->c)` is not proved for an unknown object

`q` may point one past an array, as at the call. `f` was proved to return 7.

```c filename=run.c
struct S { int b; int c; };
void g(struct S *q) { }
int f(void) { struct S x[2]; x[0].b = 1; g(x + 2); return 0; }
```

```click
verifying "run.c";

void g(struct S* q) { ensures defined(&q->c); }

int32 f() { ensures result == 7; }
```

```expect
fail: `ensures defined(&(q->c))` failed
```
