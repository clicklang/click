# A call on an element of a member array states that element

`&s->data[i]` is `s->data + i`, which steps by an element, and not
`&s->data + i`, which steps by the whole array. The facts the call hands back
name the element the first way.

```c filename=t.c
struct cell { long id; int data[4]; long wide[4]; };
void fill(int *p, int v);
void fill_wide(long *p, long v);
void f(struct cell *s, int i) { fill(&s->data[i], 5); }
void g(struct cell *s, int i) { fill_wide(&s->wide[i], 5); }
```

```click
target "x86_64-unknown-linux-gnu";
verifying "t.c";
extern void fill(int32* p, int32 v) { owns p[0..1]; ensures p[0] == v; }
extern void fill_wide(int64* p, int64 v) { owns p[0..1]; ensures p[0] == v; }

void f(struct cell* s, int32 i) {
    requires 0 <= i and i < 4;
    owns s->data[0..4];
    ensures s->data[i] == 5;
} by {
    step_until(function.exit);
    have s->data[i] == 5 by { close(); }
    close();
}

void g(struct cell* s, int32 i) {
    requires 0 <= i and i < 4;
    owns s->wide[0..4];
    ensures s->wide[i] == 5;
} by {
    step_until(function.exit);
    have s->wide[i] == 5 by { close(); }
    close();
}
```

```expect
pass
```
