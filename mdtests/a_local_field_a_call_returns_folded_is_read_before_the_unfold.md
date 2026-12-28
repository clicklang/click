# A local's field that a call returns inside a resource is read before the unfold

`fill` consumes `b->p` and returns it inside `outer(b)`, which holds it one
resource deeper. The returned resource says that the field is written, so the
C reads it without an `unfold`.

```c filename=t.c
struct box { int *p; };
void fill(struct box *b);
int f(void) {
    struct box s;
    s.p = 0;
    fill(&s);
    int d = s.p == 0;
    return d;
}
```

```click
verifying "t.c";

resource inner(b: struct box*) {
    owns b->p;
}

resource outer(b: struct box*) {
    owns inner(b);
}

extern void fill(struct box* b) {
    consumes b->p;
    produces outer(b);
}

int32 f() {
    ensures result == 0 or result == 1;
} by {
    step_until(statement(4).entry);
    unfold(outer(&s));
    unfold(inner(&s));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
