# A loop that replaces a list with no field may free the old one

`lst(h)` has no field, so the loop holds a resource of the same name before and after.
Each pass may still have freed the list and stored a new one, so `p` is not used.

```c filename=t.c
struct node { struct node *next; };
struct lst { struct node *head; };
void replace(struct lst *h);
int f(struct lst *h, struct lst *other) {
    struct node *p = h->head;
    for (int k = 0; k < 3; k++) replace(h);
    return p == 0;
}
```

```click
verifying "t.c";
resource list(l: struct node*) {
    if l != 0 {
        owns *l;
        owns allocation(l, sizeof(struct node));
        owns list(l->next);
    }
}
resource lst(h: struct lst*) {
    owns h->head;
    owns list(h->head);
}
extern void replace(struct lst* h) {
    owns lst(h);
}
int32 f(struct lst* h, struct lst* other) {
    owns lst(h);
    owns lst(other);
    ensures 0 == 0;
} by {
    unfold(lst(h));
    step();
    step();
    fold(lst(h));
    step_until(loop(0).entry);
    loop {
        decreases 3 - k;
        invariant 0 <= k;
        invariant k <= 3;
        owns lst(h);
        owns lst(other);
        maintain by {
            step_until(loop.back_edge);
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
