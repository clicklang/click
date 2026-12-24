# `&(q + 3)->nosuch` names no field

The member of a parenthesised sum was not looked up when only its address was
taken, so a field the struct does not have was accepted.

```c filename=run.c
struct S { int b; int c; };
int g(struct S *q) { return 0; }
```

```click
verifying "run.c";

int32 g(struct S* q) { ensures &(q + 3)->nosuch == &(q + 3)->b; }
```

```expect
fail: nosuch
```
