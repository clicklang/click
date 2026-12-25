# A separation of an instance survives a scope in a loop

Each iteration writes `*q`, owned beside the buffer, so the buffer address does not move.

```c filename=a_separation_of_an_instance_survives_a_scope_in_a_loop.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z) { int i = 0; while (i < 3) { *q = 1; i = i + 1; } }
```

```click
import click::separation;
verifying "a_separation_of_an_instance_survives_a_scope_in_a_loop.c";
resource fixedf(p: struct vec*) { field cap: int32; owns *p; owns p->data[0..4]; fact p->cap == cap; }
void f(struct vec* n, int32* q, int32* z) { owns l: fixedf(n); owns *q; requires separate(l, memory(*z)); ensures separate(l, memory(*z)); } by { step_until(loop(0).entry); loop { invariant 0 <= i; invariant i <= 3; decreases 3 - i; owns *q; owns l: fixedf(n); invariant separate(l, memory(*z)); maintain by { with (l) { step(); } step(); close(); } } step_until(function.exit); close(); }
```

```expect
pass
```
