# A call writes an element of a member array beside a live view

`&s->data[i]` is one `int32` into the member, for an `i` known only by its
bounds. The step must state that this element is separate from the viewed
`s->len`.

```c filename=a.c
struct cell { int len; int data[4]; int tail; };
void fill(int *p, int v);
int f(struct cell *s, int i) {
    fill(&s->data[i], 5);
    return s->data[i];
}
```

```click
verifying "a.c";

extern void fill(int32* p, int32 v) {
    owns p[0..1];
    ensures p[0] == v;
}

int32 f(struct cell* s, int32 i) {
    views s->len;
    owns s->data[0..4];
    requires 0 <= i and i < 4;
    ensures result == 5;
}
```

```expect
pass
```
