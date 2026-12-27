# A separation does not outlive a pointer moved in an open body

`f` gives `vec(v)` the cell `q` in place of its own. Only `vec(v)` as it was is
separate from `*z`, and `z` may be `q`.

```c filename=moved.c
struct vec { int *data; int len; };
void f(struct vec *v, int *q, int *z) { v->data = q; }
```

```click
verifying "moved.c";
resource cell(p: int32*) { owns *p; }
resource vec(v: struct vec*) { owns *v; owns *v->data; }

void f(struct vec* v, int32* q, int32* z) {
    owns vec(v);
    consumes cell(q);
    produces cell(old(v->data));
    requires separate(vec(v), memory(*z));
    ensures separate(vec(v), memory(*z));
} by {
    unfold(cell(q));
    with (vec(v)) { step(); }
    fold(cell(old(v->data)));
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures separate(vec(v), memory(z[0..1]))` failed
```
