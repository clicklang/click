# A separation survives a refold beside another resource

`cell(u)` has nothing to do with `l`, so holding it changes nothing. What `l`
covers is read through `n->data`, which the write leaves alone.

```c filename=t.c
struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *z, int *u) { n->len = 1; }
```

```click
resource vec(p: struct vec*) {
    field cap: int32;
    owns *p;
    owns p->data[0..4];
    fact p->cap == cap;
}
resource cell(p: int32*) { owns *p; }

verifying "t.c";

void f(struct vec* n, int32* z, int32* u) {
    owns l: vec(n);
    owns cell(u);
    requires separate(l, memory(*z));
    ensures separate(l, memory(*z));
} by {
    unfold(l);
    step();
    fold(l);
    step_until(function.exit);
    close();
}
```

```expect
pass
```
