# A containment survives a scope that writes another cell

`*q` is owned beside the buffer, so what `l` covers does not change.

```c filename=a_containment_survives_a_scope_that_writes_another_cell.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z) { *q = 1; }
```

```click
import click::separation;
verifying "a_containment_survives_a_scope_that_writes_another_cell.c";
resource fixedf(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }
void f(struct vec* n, int32* q, int32* z) { owns l: fixedf(n); owns *q; requires contains(l, memory(*z)); ensures contains(l, memory(*z)); } by { with (l) { step(); } step_until(function.exit); close(); }
```

```expect
pass
```
