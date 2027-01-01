# A loop keeps a pointer whose member it addresses

`&s->tail`, `&s->data[i]` and `&a[i]` are computed from the value of `s` or
`a`. They name no storage of the pointer variable itself, so a loop that takes
them leaves the variable as it was, with no invariant saying so.

```c filename=t.c
struct cell { int len; int data[4]; int tail; };
void fill(int *p, int v);
int member(struct cell *s, struct cell *q) { int i; for (i = 0; i < 2; i++) { fill(&s->tail, 5); } return s == q; }
int element(struct cell *s) { int i; for (i = 0; i < 2; i++) { fill(&s->data[i], 5); } return s->tail; }
int index(int *a, int *b) { int i; for (i = 0; i < 2; i++) { int *p = &a[i]; } return a == b; }
```

```click
verifying "t.c";
extern void fill(int32* p, int32 v) { owns p[0..1]; ensures p[0] == v; }
int32 member(struct cell* s, struct cell* q) {
    owns *s;
    owns *q;
    requires address(s) != address(q);
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
int32 element(struct cell* s) {
    owns *s;
    ensures result == old(s->tail);
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        owns s->data[0..4];
        invariant s->tail == old(s->tail);
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
int32 index(int32* a, int32* b) {
    owns a[0..2];
    owns b[0..2];
    requires address(a) != address(b);
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
