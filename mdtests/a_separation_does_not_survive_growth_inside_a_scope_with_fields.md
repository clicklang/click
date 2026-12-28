# A separation does not survive growth inside a scope of a resource with fields

The store inside the scope raises the length to 2, so the resource now covers
`d[1]`. Its new body is not within the one the scope opened.

```c filename=a_separation_does_not_survive_growth_inside_a_scope_with_fields.c
struct h { int cap; int len; };
void f(struct h *p, int *d) { p->len = 2; }
```

```click
verifying "a_separation_does_not_survive_growth_inside_a_scope_with_fields.c";
resource vecf(p: struct h*, d: int32*) { field tag: int32; owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d) {
    consumes *p;
    consumes d[0..2];
    requires p->len == 1;
    produces l: vecf(p, d);
    ensures separate(l, memory(d[1..2]));
} by {
    let l = fold(vecf(p, d), { tag: 0 });
    have separate(l, memory(d[1..2])) by { close(); }
    with (l) { step(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: did not retain a complete proof
```
