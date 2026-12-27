# A written-out call given a list beside a view separates the list

The call may write any node of `list(q)`, so a step with search disabled needs
the list proved separate from the viewed range. It does not ask that of the
abstract owner given with the list.

```c filename=t.c
struct node { struct node *next; };
void use(struct node *q);

int viewed(struct node *q, const int *p, int n, int i) {
    use(q);
    return p[i];
}
```

```click checked-only
verifying "t.c";

abstract resource tok(k: int32);

resource list(q: struct node*) {
    if q != 0 {
        owns *q;
        owns list(q->next);
    }
}

extern void use(struct node* q) {
    owns tok(1);
    owns list(q);
}

int32 viewed(struct node* q, const int32* p, int32 n, int32 i) {
    owns tok(1);
    owns list(q);
    views p[0..n];
    requires 0 <= i and i < n;
    ensures result == p[i];
} by {
    step();
    step();
    close();
    have result == p[i] by {
        close();
    }
    close();
}

termination by {
    check_termination_local("viewed");
    check_termination_component("viewed", normal);
    check_termination_callbacks();
    close();
}
```

```expect
fail: required evidence: separate(list(q), memory(p[0..n]))
```
