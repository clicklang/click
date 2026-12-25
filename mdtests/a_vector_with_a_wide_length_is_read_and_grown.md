# A vector whose length is not an `int` is read and grown

The written part and the spare part of the storage meet at `len`. Its type does
not change what the clauses say.

```c filename=t.c
struct vec_ul { int *data; unsigned long len; unsigned long cap; };
int read_ul(struct vec_ul *o, unsigned long i) { int r = o->data[i]; return r; }
void push_ul(struct vec_ul *o, int x) { o->data[o->len] = x; o->len = o->len + 1; }
void pop_ul(struct vec_ul *o) { o->len = o->len - 1; }
void clear_ul(struct vec_ul *o) { o->len = 0; }
struct vec_u { int *data; unsigned len; unsigned cap; };
int read_u(struct vec_u *o, unsigned i) { int r = o->data[i]; return r; }
void push_u(struct vec_u *o, int x) { o->data[o->len] = x; o->len = o->len + 1; }
void pop_u(struct vec_u *o) { o->len = o->len - 1; }
void clear_u(struct vec_u *o) { o->len = 0; }
struct vec_l { int *data; long len; long cap; };
int read_l(struct vec_l *o, long i) { int r = o->data[i]; return r; }
void push_l(struct vec_l *o, int x) { o->data[o->len] = x; o->len = o->len + 1; }
void pop_l(struct vec_l *o) { o->len = o->len - 1; }
void clear_l(struct vec_l *o) { o->len = 0; }
```

```click
verifying "t.c";

resource v_ul(o: struct vec_ul*) {
    owns *o;
    owns o->data[0..o->len];
    owns uninitialized(o->data[o->len..o->cap]);
    fact o->len <= o->cap;
    fact o->cap <= 1000;
    fact separate(memory(*o), memory(o->data[0..o->cap]));
}

int32 read_ul(struct vec_ul* o, uint64 i) {
    owns v_ul(o);
    requires i < o->len;
    ensures result == result;
} by {
    unfold(v_ul(o));
    step_until(function.exit);
    fold(v_ul(o));
    close();
}

void push_ul(struct vec_ul* o, int32 x) {
    owns v_ul(o);
    requires o->len < o->cap;
} by {
    unfold(v_ul(o));
    step_until(function.exit);
    fold(v_ul(o));
    close();
}

void pop_ul(struct vec_ul* o) {
    owns v_ul(o);
    requires 0 < o->len;
} by {
    unfold(v_ul(o));
    step_until(function.exit);
    fold(v_ul(o));
    close();
}

void clear_ul(struct vec_ul* o) {
    owns v_ul(o);
} by {
    unfold(v_ul(o));
    step_until(function.exit);
    fold(v_ul(o));
    close();
}

resource v_u(o: struct vec_u*) {
    owns *o;
    owns o->data[0..o->len];
    owns uninitialized(o->data[o->len..o->cap]);
    fact o->len <= o->cap;
    fact o->cap <= 1000;
    fact separate(memory(*o), memory(o->data[0..o->cap]));
}

int32 read_u(struct vec_u* o, uint32 i) {
    owns v_u(o);
    requires i < o->len;
    ensures result == result;
} by {
    unfold(v_u(o));
    step_until(function.exit);
    fold(v_u(o));
    close();
}

void push_u(struct vec_u* o, int32 x) {
    owns v_u(o);
    requires o->len < o->cap;
} by {
    unfold(v_u(o));
    step_until(function.exit);
    fold(v_u(o));
    close();
}

void pop_u(struct vec_u* o) {
    owns v_u(o);
    requires 0 < o->len;
} by {
    unfold(v_u(o));
    step_until(function.exit);
    fold(v_u(o));
    close();
}

void clear_u(struct vec_u* o) {
    owns v_u(o);
} by {
    unfold(v_u(o));
    step_until(function.exit);
    fold(v_u(o));
    close();
}

resource v_l(o: struct vec_l*) {
    owns *o;
    owns o->data[0..o->len];
    owns uninitialized(o->data[o->len..o->cap]);
    fact 0 <= o->len;
    fact o->len <= o->cap;
    fact o->cap <= 1000;
    fact separate(memory(*o), memory(o->data[0..o->cap]));
}

int32 read_l(struct vec_l* o, int64 i) {
    owns v_l(o);
    requires 0 <= i;
    requires i < o->len;
    ensures result == result;
} by {
    unfold(v_l(o));
    step_until(function.exit);
    fold(v_l(o));
    close();
}

void push_l(struct vec_l* o, int32 x) {
    owns v_l(o);
    requires o->len < o->cap;
} by {
    unfold(v_l(o));
    step_until(function.exit);
    fold(v_l(o));
    close();
}

void pop_l(struct vec_l* o) {
    owns v_l(o);
    requires 0 < o->len;
} by {
    unfold(v_l(o));
    step_until(function.exit);
    fold(v_l(o));
    close();
}

void clear_l(struct vec_l* o) {
    owns v_l(o);
} by {
    unfold(v_l(o));
    step_until(function.exit);
    fold(v_l(o));
    close();
}
```

```expect
pass
```
