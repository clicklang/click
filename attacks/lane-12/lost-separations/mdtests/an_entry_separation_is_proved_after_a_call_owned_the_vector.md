# An entry separation is proved after a call that owned the vector

`*q` was owned beside the vector at entry. What the call did since cannot change that.

```c filename=an_entry_separation_is_proved_after_a_call_owned_the_vector.c
struct vec { int *data; int len; int cap; };
void bump(struct vec *p) { }
void f(struct vec *n, int *q, int *z) { bump(n); }
```

```click
import click::separation;
verifying "an_entry_separation_is_proved_after_a_call_owned_the_vector.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; }
void bump(struct vec* p) { owns m: vecf(p); } by { step_until(function.exit); close(); }
void f(struct vec* n, int32* q, int32* z) { owns l: vecf(n); owns *q;  } by { step(); have separate(memory(*q), at(function.entry, l)) by { close(); } step_until(function.exit); close(); }
```

```expect
pass
```
