# Opening a list does not make an unwritten payload readable

`n->v` is never written. Folding and opening the list reads `n->next` alone, so it
says nothing about `n->v`.

```c filename=payload.c
struct node { int v; struct node *next; };
int f(struct node *n, unsigned char *p) {
    n->next = 0;
    return n->v;
}
```

```click
resource list(p: struct node*) {
    if p != 0 {
        owns uninitialized(p->v);
        owns p->next;
        owns list(p->next);
    }
}

verifying "payload.c";

int32 f(struct node* n, uint8* p) {
    requires n != 0;
    consumes uninitialized(*n);
    owns uninitialized(p[0..4]);
    ensures result == result;
} by {
    step();
    fold(list(n->next));
    fold(list(n));
    unfold(list(n));
    step_until(function.exit);
    close();
}
```

```expect
fail: read of uninitialized storage
```
