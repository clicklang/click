# A separation does not outlive a struct field the resource views

`vec` covers `d[0..p->len]` but only views `*p`, which the caller owns through
`p->len`. After `bump` sets the length to 2, `vec` covers `d[1]`.

```c filename=a_separation_does_not_outlive_a_struct_field_the_resource_views.c
struct h { int cap; int len; };
void bump(struct h *p) { p->len = 2; }
void f(struct h *p, int *d) { bump(p); }
```

```click
verifying "a_separation_does_not_outlive_a_struct_field_the_resource_views.c";
resource vec(p: struct h*, d: int32*) { views *p; owns d[0..p->len]; }
void bump(struct h* p) { owns p->len; ensures p->len == 2; } by { step_until(function.exit); close(); }
void f(struct h* p, int32* d) {
    owns vec(p, d);
    owns p->len;
    requires separate(vec(p, d), memory(d[1..2]));
    ensures separate(vec(p, d), memory(d[1..2]));
} by { step_until(function.exit); close(); }
```

```expect
fail: the contract's `views` clause overlaps its own `owns` clause
```
