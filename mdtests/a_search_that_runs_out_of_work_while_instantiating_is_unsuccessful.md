# A search that runs out of work while instantiating is unsuccessful

The loop's invariants give the search many facts to instantiate, and its work
budget runs out inside one of them. The search drops that instance and reports
that it was unsuccessful.

```c filename=g.c
struct sp { int32 a; int32 b; };
struct hp { int32 *p; int32 *q; };
int32 *gp;

int32 f(int32 *m) {
    int32 x = 1;
    int32 y = 8;
    int32 w[2];
    w[0] = 1;
    w[1] = 6;
    struct sp s;
    s.b = 5;
    struct sp t;
    t.a = 7;
    int32 *p = &s.a;
    int32 *q = &x;
    struct hp h;
    h.p = &t.a;
    h.q = &w[1];
    int32 *pa[2];
    pa[0] = &x;
    gp = same(&m[0]);
    unsigned long z = (unsigned long)&y;
    int32 i = 0;
    for (; i < 4; i++) {
        pa[0] = same(q);
        q = (int32 *)z;
    }
}
```

```click
verifying "g.c";

extern int32 *same(int32 *p) {
    ensures result == p;
}

int32 f(int32 *m) {
    owns gp;
    owns m[0..2];
    requires m[0] == 5;
    requires m[1] == 7;
    ensures result == 5;
} by {
    step_until(loop(0).entry);
    loop {
        invariant y == 8;
        invariant w[0] == 1;
        invariant w[1] == 6;
        invariant s.b == 5;
        invariant t.a == 7;
        invariant m[0] == 5;
        invariant m[1] == 7;
        invariant p == &s.a;
        invariant i == 0 implies q == &x;
        invariant i == 1 implies q == &y;
        invariant i == 2 implies q == &y;
        invariant i == 3 implies q == &y;
        invariant i == 4 implies q == &y;
        invariant h.p == &t.a;
        invariant h.q == &w[1];
        invariant i == 0 implies pa[0] == &x;
        invariant i == 1 implies pa[0] == &x;
        invariant i == 2 implies pa[0] == &y;
        invariant i == 3 implies pa[0] == &y;
        invariant i == 4 implies pa[0] == &y;
        invariant gp == &m[0];
        invariant 0 <= i and i <= 4;
    }
}
```

```expect
fail: verification budget exhausted
```
