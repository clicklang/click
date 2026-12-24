# Observing a list does not make a buffer beside it readable

The list comes from the caller. What its folds established covers the links it
reads, not the bytes of `p`, which nothing wrote.

```c filename=buffer.c
struct node { int v; struct node *next; };
int f(struct node *h, unsigned char *p) {
    if (h->next != 0) {
        return p[0];
    }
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

verifying "buffer.c";

int32 f(struct node* h, uint8* p) {
    requires h != 0;
    owns list(h);
    owns uninitialized(p[0..4]);
    ensures 0 <= result;
} by {
    unfold(list(h));
    if h->next != 0 {
        step_until(function.exit);
        fold(list(h));
        close();
    } else {
        step_until(function.exit);
        fold(list(h));
        close();
    }
}
```

```expect
fail: `step()` could not verify C operation
```
