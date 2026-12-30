# A loop that stores through a member address changes the member

Keeping `s` keeps the pointer, not the memory it points to.

```c filename=t.c
struct cell { int len; int data[4]; int tail; };
void fill(int *p, int v);
int f(struct cell *s) { int i; for (i = 0; i < 2; i++) { fill(&s->data[i], 5); } return s->data[1]; }
```

```click
verifying "t.c";
extern void fill(int32* p, int32 v) { owns p[0..1]; ensures p[0] == v; }
int32 f(struct cell* s) {
    owns *s;
    ensures result == old(s->data[1]);
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        owns s->data[0..4];
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == old(s->data[1])` failed
```
