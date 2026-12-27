# A clause that mentions a member address claims nothing about bounds

Every caller meets `&q->c == &q->c`, whatever `q` is, so `g` learns nothing from
it and may not form `&q->c`. `requires defined(&q->c)` is the clause that claims
the bounds.

```c filename=run.c
struct S { int b; int c; };
int g(struct S *q) { int *t = &q->c; return 0; }
int f(struct S *q) { return g(q); }
int main(void) { struct S x[2]; x[0].b = 1; return f(x + 2); }
```

```click
verifying "run.c";

int32 g(struct S* q) { requires &q->c == &q->c; ensures result == 0; }

int32 f(struct S* q) { ensures result == 0; }

int32 main() { ensures result == 0; }
```

```expect
fail: pointer arithmetic left the pointed-to object
```
