# A containment can name a resource of null

`0` in `contains(list(n), list(0))` is the null `struct node*` the resource
takes, so the goal is the fact opening `list(n)` records. It was read as an
`int32` zero, and the listed fact did not prove it.

```c filename=clear.c
struct node { int v; struct node *next; };
int f(struct node *n) {
    n->next = 0;
    return 0;
}
```

```click
resource list(p: struct node*) {
    if p != 0 {
        owns *p;
        owns list(p->next);
    }
}
verifying "clear.c";
int32 f(struct node* n) {
    requires n != 0;
    consumes *n;
    ensures result == 0;
} by {
    step();
    fold(list(n->next));
    fold(list(n));
    unfold(list(n));
    have contains(list(n), list(0)) by { close(); }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
