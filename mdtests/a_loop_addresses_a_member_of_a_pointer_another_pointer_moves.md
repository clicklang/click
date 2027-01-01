# A loop addresses a member of a pointer another pointer moves

`z` holds the address of `s` from before the loop, and the loop changes `s`
through it.

```c filename=t.c
struct cell { int len; int data[4]; int tail; };
int f(struct cell *s, struct cell *q) { int i; struct cell **z = &s; for (i = 0; i < 2; i++) { *z = q; int *p = &s->tail; } return s == q; }
```

```click
verifying "t.c";
int32 f(struct cell* s, struct cell* q) {
    owns *s;
    owns *q;
    requires address(s) != address(q);
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 2;
        invariant s == q or address(s) != address(q);
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 0` failed
```
