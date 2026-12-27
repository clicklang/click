# A separation survives a write in an open body that moves no piece

Each write leaves `v->data` as it was, so `vec(v)` closes over the cells it
opened with and stays separate from `*z`, which `f` does not own. The last
function moves the pointer and moves it back.

```c filename=kept.c
struct vec { int *data; int len; };
void write_data(struct vec *v, int *q, int *z) { v->data[0] = 3; }
void write_field(struct vec *v, int *q, int *z) { v->len = 3; }
void write_beside(struct vec *v, int *q, int *z) { *q = 3; }
void move_back(struct vec *v, int *q, int *z) {
    int *old = v->data;
    v->data = q;
    v->data = old;
}
```

```click
verifying "kept.c";
resource vec(v: struct vec*) { owns *v; owns v->data[0..4]; }

void write_data(struct vec* v, int32* q, int32* z) {
    owns vec(v);
    owns *q;
    requires separate(vec(v), memory(*z));
    ensures separate(vec(v), memory(*z));
} by {
    with (vec(v)) { step(); }
    step_until(function.exit);
    close();
}

void write_field(struct vec* v, int32* q, int32* z) {
    owns vec(v);
    owns *q;
    requires separate(vec(v), memory(*z));
    ensures separate(vec(v), memory(*z));
} by {
    with (vec(v)) { step(); }
    step_until(function.exit);
    close();
}

void write_beside(struct vec* v, int32* q, int32* z) {
    owns vec(v);
    owns *q;
    requires separate(vec(v), memory(*z));
    ensures separate(vec(v), memory(*z));
} by {
    with (vec(v)) { step(); }
    step_until(function.exit);
    close();
}

void move_back(struct vec* v, int32* q, int32* z) {
    owns vec(v);
    owns *q;
    requires separate(vec(v), memory(*z));
    ensures separate(vec(v), memory(*z));
} by {
    with (vec(v)) { step(); step(); step(); step(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
