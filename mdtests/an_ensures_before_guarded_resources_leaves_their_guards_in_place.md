# An `ensures` before guarded resources leaves their guards in place

Each returned resource is owed under the condition written around it, whatever
other clauses come first.

```c filename=guards.c
struct pb { int *buf; int bpos; int size; };
int f(struct pb *p, int m) {
    if (p->size >= m) return 0;
    return -1;
}
```

```click
verifying "guards.c";

resource sized(p: struct pb *, n: int32) {
    owns p->buf;
    owns p->size;
    fact n <= p->size;
}

int32 f(struct pb *p, int32 m) {
    requires p != 0;
    requires 0 <= p->bpos and p->bpos < 1000;
    owns p->bpos;
    ensures p->bpos == old(p->bpos);
    consumes sized(p, p->bpos + 1);
    if result == 0 { produces sized(p, m); }
    if result != 0 { produces sized(p, p->bpos + 1); }
} by {
    unfold(sized(p, p->bpos + 1));
    if p->size >= m {
        step_until(function.exit);
        fold(sized(p, m));
        close();
    } else {
        step_until(function.exit);
        fold(sized(p, p->bpos + 1));
        close();
    }
}
```

```expect
pass
```
