# A clause over a displaced struct pointer is a type error

A resource clause cannot step a struct pointer by `+` or `-`. The refusal names
the contract's form and what to write instead, not an internal error.

```c filename=run.c
struct S { int b; int c; };
void f(struct S *q) { q[1].c = 7; }
```

```click
verifying "run.c";

void f(struct S* q) { owns (q + 1)->c; }
```

```expect
fail: `(q + 1)->c` steps a struct pointer by `+` or `-`
```
