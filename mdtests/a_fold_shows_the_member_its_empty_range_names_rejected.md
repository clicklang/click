# A fold shows the member an empty range names

Unfolding `R(q)` tells `g` that `q->a` lies in the object `q` designates, so the
fold in `f`, which knows nothing about `q`, has to show it, though the body holds
no byte.

```c filename=run.c
struct S { int b; int a[4]; };
int g(struct S *q) { int *t = &q->a[0]; return 0; }
int f(struct S *q) { return g(q); }
int main(void) { struct S x[2]; x[0].b = 1; return f(x + 2); }
```

```click
resource R(q: struct S*) { owns q->a[0..0]; }

verifying "run.c";

int32 g(struct S* q) {
    owns R(q);
    ensures result == 0;
} by {
    unfold(R(q));
    step_until(function.exit);
    fold(R(q));
    close();
}

int32 f(struct S* q) {
    ensures result == 0;
} by {
    fold(R(q));
    step_until(function.exit);
    close();
}

int32 main() { ensures result == 0; }
```

```expect
fail: could not lower `fold(R(q))` body
```
