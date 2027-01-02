# An external description alone cannot separate an unknown list

The caller keeps a cell disjoint from the head. Only a proof of the
helper's frame rule could also separate the chain behind that head.

```c filename=stack.c
#include <stdatomic.h>

struct node { struct node *next; };
struct stack { struct node *top; };

void take(atomic_int *p, struct stack *s);

void twice(atomic_int *p, struct stack *s, int *x) {
    (void)x;
    take(p, s);
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "stack.c";

resource chain(n: struct node*) {
    if n != 0 {
        owns n->next;
        owns chain(n->next);
    }
}

resource contents(s: struct stack*) {
    owns s->top;
    owns chain(s->top);
}

resource spin(p: void*, s: struct stack*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of contents(s);
}

extern void take(atomic_int* p, struct stack* s) {
    shares spin(p, s) as guard;
    produces contents(s);
}

void twice(atomic_int* p, struct stack* s, int32* x) {
    requires separate(memory(*x), memory(s->top));
    owns *x;
    shares spin(p, s) as guard;
    produces contents(s);
} by {
    step();
    step(take, { guard: guard });
    step();
    close();
}
```

```expect
fail: cannot establish separation of returned memory
```
