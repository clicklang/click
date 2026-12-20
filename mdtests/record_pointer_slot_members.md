# Read a field through a saved node pointer

The slot holds a pointer to a node. After one subscript the resource clause
and the postcondition must find the same `key` field past the first member.

```c filename=nodes.c
struct node { long stamp; int key; };
struct entry { struct node **slot; };

void set_key(struct entry *p) {
    (*p->slot)->key = 42;
}
```

```click
verifying "nodes.c";

void set_key(struct entry* p) {
    owns p->slot;
    owns p->slot[0..1];
    owns p->slot[0]->key;

    let saved = old(p->slot[0]);
    ensures p->slot[0] == saved and saved->key == 42;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
