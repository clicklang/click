# A separation survives a branch that writes in an open body

Each arm writes a field of `*v` inside `with (vec(v))` and moves no piece of
it, so where the arms meet `vec(v)` covers what it did and is still separate
from `*z`. In `one_arm` only one arm writes. In `nested` the arms open a
resource inside another. In `exchange` the two pointers of one body trade
places, which leaves its cells the same.

```c filename=arms.c
struct vec { int *data; int len; };
struct box { struct vec *v; int tag; };
struct two { int *a; int *b; };
void both_arms(struct vec *v, int *q, int *z) {
    if (*q > 0) { v->len = 1; } else { v->len = 2; }
}
void one_arm(struct vec *v, int *q, int *z) {
    if (*q > 0) { v->len = 1; }
    v->len = 2;
}
void nested(struct box *b, int *q, int *z) {
    if (*q > 0) { b->v->len = 1; } else { b->tag = 2; }
}
void exchange(struct two *t, int *z) {
    int *a = t->a;
    t->a = t->b;
    t->b = a;
}
```

```click
verifying "arms.c";
resource vec(v: struct vec*) { owns *v; owns *v->data; }
resource box(b: struct box*) { owns *b; owns vec(b->v); }
resource two(t: struct two*) { owns *t; owns *t->a; owns *t->b; }

void both_arms(struct vec* v, int32* q, int32* z) {
    owns vec(v);
    owns *q;
    requires separate(vec(v), memory(*z));
    ensures separate(vec(v), memory(*z));
} by {
    if *q > 0 {
        step();
        with (vec(v)) { step(); }
    } else {
        step();
        with (vec(v)) { step(); }
    }
    step_until(function.exit);
    close();
}

void one_arm(struct vec* v, int32* q, int32* z) {
    owns vec(v);
    owns *q;
    requires separate(vec(v), memory(*z));
    ensures separate(vec(v), memory(*z));
} by {
    if *q > 0 {
        step();
        with (vec(v)) { step(); }
    } else {
        step();
        step();
    }
    with (vec(v)) { step(); }
    step_until(function.exit);
    close();
}

void nested(struct box* b, int32* q, int32* z) {
    owns box(b);
    owns *q;
    requires separate(box(b), memory(*z));
    ensures separate(box(b), memory(*z));
} by {
    if *q > 0 {
        step();
        with (box(b)) { with (vec(b->v)) { step(); } }
    } else {
        step();
        with (box(b)) { step(); }
    }
    step_until(function.exit);
    close();
}

void exchange(struct two* t, int32* z) {
    owns two(t);
    requires separate(two(t), memory(*z));
    ensures separate(two(t), memory(*z));
} by {
    step();
    step();
    with (two(t)) { step(); step(); step(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
