# A cell of a block a call ended is not readable

Ending the block changes no byte of another, but its own cells are gone.

```c filename=t.c
struct node { struct node *next; int v; };
void end(int *o, struct node *p);
int f(int *a, struct node *p) {
    end(a, p);
    return p->v;
}
```

```click
verifying "t.c";

extern void end(int32* o, struct node* p) {
    owns o[0..1];
    consumes *p;
    consumes allocation(p, sizeof(struct node));
}

int32 f(int32* a, struct node* p) {
    owns a[0..1];
    requires p != 0;
    consumes *p;
    consumes allocation(p, sizeof(struct node));
}
```

```expect
fail: invalid memory access
```
