# An entry separation is proved with a vector open

`*q` was owned beside the vector at entry.

```c filename=an_entry_separation_is_proved_with_a_vector_open.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z) { *q = 1; }
```

```click
import click::separation;
verifying "an_entry_separation_is_proved_with_a_vector_open.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; }
void f(struct vec* n, int32* q, int32* z) { owns l: vecf(n); owns *q;  } by { unfold(l); have separate(memory(*q), at(function.entry, l)) by { close(); } fold(l); step_until(function.exit); close(); }
```

```expect
pass
```
