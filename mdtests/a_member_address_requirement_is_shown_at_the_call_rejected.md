# A call shows `requires defined(&q->c)`

`g` forms `&q->c`. `f` calls it with a pointer it knows nothing about, and used
to meet the requirement for free, so `main` was proved although `&x[2].c` lies
outside the array, which C leaves undefined.

```c filename=run.c
struct S { int b; int c; };
int g(struct S *q) { int *r = &q->c; return 0; }
int f(struct S *q) { return g(q); }
int main(void) { struct S x[2]; x[0].b = 1; return f(x + 2); }
```

```click
verifying "run.c";

int32 g(struct S* q) { requires defined(&q->c); ensures result == 0; }

int32 f(struct S* q) { ensures result == 0; }

int32 main() { ensures result == 0; }
```

```expect
fail: precondition clause 1 of `g`
```
