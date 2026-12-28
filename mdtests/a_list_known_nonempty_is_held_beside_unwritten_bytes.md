# A list known to be nonempty is held beside unwritten bytes

Expanding `list(h)` at entry reads `h->next`. That read names a value, so an
unwritten buffer held beside the list does not split it into two cases.

```c filename=t.c
struct node { struct node *next; };
int f(struct node *h, unsigned char *b) { return 1; }
```

```click
resource list(p: struct node*) {
    if p != 0 {
        owns p->next;
        owns list(p->next);
    }
}

verifying "t.c";

int32 f(struct node* h, uint8* b) {
    requires h != 0;
    owns list(h);
    owns uninitialized(b[0..4]);
    ensures result == 1;
}
```

```expect
pass
```
