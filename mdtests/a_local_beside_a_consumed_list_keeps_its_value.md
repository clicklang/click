# A local beside a consumed list keeps its value

The list `w` consumes cannot hold `x`, whose value the caller still has.

```c filename=t.c
struct N { struct N *next; int v; };
struct N *w(struct N *l);
int f(struct N *n, struct N *m) {
    int x;
    x = 3;
    m->v = 1;
    m->next = 0;
    n->next = m;
    struct N *r = w(n);
    return x;
}
```

```click
verifying "t.c";
resource list(l: struct N*) {
    if l != 0 {
        owns l->next;
        owns l->v;
        owns list(l->next);
    }
}
extern struct N* w(struct N* l) {
    requires l != 0;
    consumes list(l);
    produces uninitialized(result->v);
    ensures result == old(l->next);
}
int32 f(struct N* n, struct N* m) {
    consumes n->v;
    consumes n->next;
    consumes m->v;
    consumes m->next;
    requires n != 0;
    requires m != 0;
    ensures result == 3;
} by {
    step();
    step();
    step();
    step();
    step();
    fold(list(0));
    fold(list(m));
    fold(list(n));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
