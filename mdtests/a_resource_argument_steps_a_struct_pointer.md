# A resource argument steps a struct pointer

`three(a + 1)` is the box after `a`: the step is as wide as the struct, as in C.

```c filename=a_resource_argument_steps_a_struct_pointer.c
struct box { int *p; int n; };
void keep(struct box *b);
void keep_next(struct box *b);

int next(struct box *a) { return a[1].n; }
int at(struct box *a, int i) { return a[i].n; }
int before(struct box *a) { return a[-1].n; }
int lent(struct box *a) { keep(a + 1); keep_next(a); return a[1].n; }
int made(struct box *a) { a[1].n = 3; return 0; }
int inside(struct box *a) { return a[1].n; }
```

```click
verifying "a_resource_argument_steps_a_struct_pointer.c";

resource three(b: struct box*) {
    owns *b;
    fact b->n == 3;
}
resource pair(b: struct box*) {
    owns three(b);
    owns three(b + 1);
}

extern void keep(struct box* b) { owns three(b); }
extern void keep_next(struct box* b) { owns three(b + 1); }

int32 next(struct box* a) {
    owns three(a + 1);
    ensures result == 3;
}
int32 at(struct box* a, int32 i) {
    requires 0 <= i and i < 9;
    owns three(a + i);
    ensures result == 3;
}
int32 before(struct box* a) {
    owns three(a - 1);
    ensures result == 3;
}
int32 lent(struct box* a) {
    owns three(a + 1);
    ensures result == 3;
}
int32 made(struct box* a) {
    consumes a[0..2];
    produces three(a + 1);
    produces a[0..1];
}
int32 inside(struct box* a) {
    consumes pair(a);
    produces three(a);
    produces three(a + 1);
    ensures result == 3;
} by {
    unfold(pair(a));
    unfold(three(a + 1));
    step();
}
```

```expect
pass
```
