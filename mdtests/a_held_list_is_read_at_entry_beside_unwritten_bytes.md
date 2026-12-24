# A held list is read at entry beside unwritten bytes

The list's address is loaded from `*q`, so its cells are named by a pointer that
no spelling places apart from the buffer `p`. The fold of the held list read each
link, so entry does not ask again whether one is written.

```c filename=entry.c
struct node { int v; struct node *next; };
int f(struct node **q, unsigned char *p) {
    struct node *h = *q;
    if (h != 0) {
        return 1;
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

verifying "entry.c";

int32 f(struct node** q, uint8* p) {
    requires *q != 0;
    owns *q;
    owns list(*q);
    owns uninitialized(p[0..4]);
    ensures 0 <= result;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
