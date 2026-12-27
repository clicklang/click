# A separation is not read from a state where the resource had grown

`l` covers `d[0..1]` at first and is refolded over `d[0..2]`. The function
owned `d[1]` beside the first one only, so a claim that names a later point is
refused.

```c filename=a_separation_is_not_read_from_a_state_where_the_resource_had_grown.c
struct h { int cap; int len; };
void touch(int *q) { *q = 5; }
void keep(struct h *n, int *d) { }
void eat(struct h *n, int *d) { }
void f(struct h *n, int *d, int *q) { touch(q); n->len = 2; touch(q); eat(n, d); }
```

```click
verifying "a_separation_is_not_read_from_a_state_where_the_resource_had_grown.c";
resource vec(p: struct h*, d: int32*) { field tag: int32; owns *p; owns d[0..p->len]; }
void touch(int32* q) { owns *q; } by { step_until(function.exit); close(); }
void keep(struct h* n, int32* d) { owns l: vec(n, d); } by { step_until(function.exit); close(); }
void eat(struct h* n, int32* d) { consumes l: vec(n, d); } by { step_until(function.exit); close(); }
void f(struct h* n, int32* d, int32* q) { consumes *n; consumes d[0..2]; owns *q; requires n->len == 1; } by {
    let l = fold(vec(n, d), { tag: 0 });
    step();
    unfold(l);
    step();
    let l = fold(vec(n, d), { tag: 0 });
    step_until(function.exit);
    have separate(at(call(eat, 0).entry, l), memory(d[1..2])) by { close(); }
    close();
}
```

```expect
fail: could not establish `separate(
```
