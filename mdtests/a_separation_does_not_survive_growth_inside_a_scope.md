# A separation does not survive growth inside a scope

The store inside the scope raises the length to 2, so the resource now covers
`d[1]`. Its new body is not within the one the scope opened.

```c filename=a_separation_does_not_survive_growth_inside_a_scope.c
struct h { int cap; int len; };
void f(struct h *p, int *d) { p->len = 2; }
```

```click
verifying "a_separation_does_not_survive_growth_inside_a_scope.c";
resource vec(p: struct h*, d: int32*) { owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d) {
    consumes *p;
    consumes d[0..2];
    requires p->len == 1;
    produces vec(p, d);
    ensures separate(vec(p, d), memory(d[1..2]));
} by {
    fold(vec(p, d));
    have separate(vec(p, d), memory(d[1..2])) by { close(); }
    with (vec(p, d)) { step(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: did not retain a complete proof
```
