# A separation is not read from a state where the resource was open

At `touch`'s entry the state lists `vec(n, d)` beside the body the scope opened,
so owning both there does not make them separate.

```c filename=a_separation_is_not_read_from_a_state_where_the_resource_was_open.c
struct h { int cap; int len; };
void touch(int *q) { *q = 5; }
void f(struct h *n, int *d, int *q) { *q = 1; touch(q); }
```

```click
verifying "a_separation_is_not_read_from_a_state_where_the_resource_was_open.c";
resource vec(p: struct h*, d: int32*) { owns *p; owns d[0..p->len]; }
void touch(int32* q) { owns *q; } by { step_until(function.exit); close(); }
void f(struct h* n, int32* d, int32* q) { owns vec(n, d); owns *q; } by {
    with (vec(n, d)) { step(); step(); }
    step_until(function.exit);
    have separate(at(call(touch, 0).entry, vec(n, d)), memory(*n)) by { close(); }
    close();
}
```

```expect
fail: could not establish `separate(
```
