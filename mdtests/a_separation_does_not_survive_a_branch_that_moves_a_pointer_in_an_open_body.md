# A separation does not survive a branch that moves a pointer in an open body

One arm exchanges the cells of `v` and `w`, and `z` may point to the one `w`
had. The other arm keeps every piece. Where the arms meet, `vec(v)` need not be
separate from `*z`.

```c filename=arm.c
struct vec { int *data; int len; };
void f(struct vec *v, struct vec *w, int *q, int *z) {
    int *old = v->data;
    if (*q > 0) { v->data = w->data; w->data = old; } else { v->len = 2; }
}
```

```click
verifying "arm.c";
resource vec(v: struct vec*) { owns *v; owns *v->data; }

void f(struct vec* v, struct vec* w, int32* q, int32* z) {
    owns vec(v);
    owns vec(w);
    owns *q;
    requires separate(vec(v), memory(*z));
    ensures separate(vec(v), memory(*z));
} by {
    with (vec(v)) { step(); step(); }
    if *q > 0 {
        step();
        with (vec(v)) { with (vec(w)) { step(); step(); } }
    } else {
        step();
        with (vec(v)) { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures separate(vec(v), memory(z[0..1]))` failed
```
