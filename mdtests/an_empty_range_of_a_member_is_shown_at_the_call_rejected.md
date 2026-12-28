# A call shows the member an empty range names

`views q->a[0..0]` holds no byte, so any caller can supply it, but `g` then forms
`&q->a[0]` from the member it selects. The call shows that `q->a` lies in the
object `q` designates. `f` knows nothing about `q`, and `main` passes a pointer
one past the array.

```c filename=run.c
struct S { int b; int a[4]; };
int g(struct S *q) { int *t = &q->a[0]; return 0; }
int f(struct S *q) { return g(q); }
int main(void) { struct S x[2]; x[0].b = 1; return f(x + 2); }
```

```click
verifying "run.c";

int32 g(struct S* q) { views q->a[0..0]; ensures result == 0; }

int32 f(struct S* q) { ensures result == 0; }

int32 main() { ensures result == 0; }
```

```expect
fail: access outside the subobject the pointer designates
```
