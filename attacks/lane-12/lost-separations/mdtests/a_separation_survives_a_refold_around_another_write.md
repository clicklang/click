# A separation survives a refold around another write

`*q` is owned beside the vector, so the write leaves the buffer address and capacity alone.

```c filename=a_separation_survives_a_refold_around_another_write.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z) { *q = 1; }
```

```click
import click::separation;
verifying "a_separation_survives_a_refold_around_another_write.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; }
void f(struct vec* n, int32* q, int32* z) { owns l: vecf(n); owns *q; requires separate(l, memory(*z)); ensures separate(l, memory(*z)); } by { unfold(l); step(); fold(l); step_until(function.exit); close(); }
```

```expect
pass
```
