# Producing an empty member range shows the member

`produces q->a[0..0]` tells the caller that `a` lies in the object `q` points
into. The range has no byte to be missing at the exit, so the clause itself must
be shown.

```c filename=run.c
struct S { int b; int a[4]; };
int g(struct S *q) { return 0; }
```

```click
verifying "run.c";

int32 g(struct S* q) { produces q->a[0..0]; }
```

```expect
fail: access outside the subobject the pointer designates
```
