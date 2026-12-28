# A containment does not survive shrinking while the resource is open

`vec` first covers `d[1]`. The store lowers the length to 1, and the refolded
resource leaves `d[1]` outside.

```c filename=a_containment_does_not_survive_shrinking_while_open.c
struct h { int cap; int len; };
void f(struct h *p, int *d) { p->len = 1; }
```

```click
verifying "a_containment_does_not_survive_shrinking_while_open.c";
resource vec(p: struct h*, d: int32*) { owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d) {
    consumes *p;
    consumes d[0..2];
    requires p->len == 2;
    produces vec(p, d);
    produces d[1..2];
    ensures contains(vec(p, d), memory(d[1..2]));
} by {
    fold(vec(p, d));
    have contains(vec(p, d), memory(d[0..2])) by { observe(vec(p, d)); close(); }
    unfold(vec(p, d));
    step();
    fold(vec(p, d));
    step_until(function.exit);
    close();
}
```

```expect
fail: did not retain a complete proof
```
