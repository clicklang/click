# A separation survives a write made while its resource is open

The body given back covers what the opening exposed: a write to `*q` or to `cap`
leaves `d[0..p->len]` as it was. So the resource covers the same bytes and stays
separate from `*z`, which nobody here owns.

```c filename=a_separation_survives_a_write_while_its_resource_is_open.c
struct h { int cap; int len; };
void scope(struct h *p, int *d, int *q, int *z) { *q = 1; }
void scope_field(struct h *p, int *d, int *q, int *z) { p->cap = 1; }
void refold(struct h *p, int *d, int *q, int *z) { *q = 1; }
void named(struct h *p, int *d, int *q, int *z) { p->cap = 1; }
void named_refold(struct h *p, int *d, int *q, int *z) { *q = 1; }
```

```click
verifying "a_separation_survives_a_write_while_its_resource_is_open.c";
resource vec(p: struct h*, d: int32*) { owns *p; owns d[0..p->len]; }
resource vecf(p: struct h*, d: int32*) { field tag: int32; owns *p; owns d[0..p->len]; }
void scope(struct h* p, int32* d, int32* q, int32* z) {
    owns vec(p, d);
    owns *q;
    requires separate(vec(p, d), memory(*z));
    ensures separate(vec(p, d), memory(*z));
} by {
    with (vec(p, d)) { step(); }
    step_until(function.exit);
    close();
}
void scope_field(struct h* p, int32* d, int32* q, int32* z) {
    owns vec(p, d);
    owns *q;
    requires separate(vec(p, d), memory(*z));
    ensures separate(vec(p, d), memory(*z));
} by {
    with (vec(p, d)) { step(); }
    step_until(function.exit);
    close();
}
void refold(struct h* p, int32* d, int32* q, int32* z) {
    owns vec(p, d);
    owns *q;
    requires separate(vec(p, d), memory(*z));
    ensures separate(vec(p, d), memory(*z));
} by {
    unfold(vec(p, d)); step(); fold(vec(p, d));
    step_until(function.exit);
    close();
}
void named(struct h* p, int32* d, int32* q, int32* z) {
    owns l: vecf(p, d);
    owns *q;
    requires separate(l, memory(*z));
    ensures separate(l, memory(*z));
} by {
    with (l) { step(); }
    step_until(function.exit);
    close();
}
void named_refold(struct h* p, int32* d, int32* q, int32* z) {
    owns l: vecf(p, d);
    owns *q;
    requires separate(l, memory(*z));
    ensures separate(l, memory(*z));
} by {
    unfold(l); step(); fold(l);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
