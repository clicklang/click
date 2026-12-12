# Reveal a pointer-valued conditional

Reveal the function before the tag is known. Both paths must establish the returned pointer.

```c filename=reveal_pointer_conditional.c
struct node { int key; };
struct node *start(unsigned long tag, struct node *parent) {
    return (tag & 1) ? parent : 0;
}
```

```click
verifying "reveal_pointer_conditional.c";

function repair_start(tag: uint64, parent: struct node*) -> struct node* {
    if (tag & 1) == 0 { 0 } else { parent }
}

struct node* start(uint64 tag, struct node* parent) {
    ensures result == repair_start(tag, parent);
} by {
    reveal(repair_start(tag, parent));
}
```

```expect
pass
```
