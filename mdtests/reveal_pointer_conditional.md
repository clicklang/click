# Reveal a pointer-valued conditional

Reveal the function before the tag is known. Rewrite the whole conditional before splitting on its guard. Both paths must establish the returned pointer.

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
    have repair_start(tag, parent) == (if (tag & 1) == 0 { 0 } else { parent }) by {
        rewrite(repair_start(tag, parent), if (tag & 1) == 0 { 0 } else { parent });
        close();
    }
    if (tag & 1) == 0 {
        have repair_start(tag, parent) == 0 by {
            rewrite(repair_start(tag, parent), if (tag & 1) == 0 { 0 } else { parent });
            close();
        }
    } else {
        have repair_start(tag, parent) == parent by {
            rewrite(repair_start(tag, parent), if (tag & 1) == 0 { 0 } else { parent });
            close();
        }
    }
}
```

```expect
pass
```
