# A separation from a fixed buffer survives a scope

Only the buffer address is read from memory, and the write is to another owned cell.

```c filename=a_separation_from_a_fixed_buffer_survives_a_scope.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z) { *q = 1; }
```

```click
import click::separation;
verifying "a_separation_from_a_fixed_buffer_survives_a_scope.c";
resource fixedf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..4]; fact p->len == len; }
void f(struct vec* n, int32* q, int32* z) { owns l: fixedf(n); owns *q; requires separate(l, memory(*z)); ensures separate(l, memory(*z)); } by { with (l) { step(); } step_until(function.exit); close(); }
```

```expect
pass
```
