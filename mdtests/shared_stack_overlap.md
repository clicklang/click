# A symbolic result cannot duplicate the fixed part of a changing payload

An ordinary wrapper around the list must preserve the conflict at
`s->top`. The links can change, but every positive unit needs that cell.

```c filename=stack.c
#include <stdatomic.h>

struct node { struct node *next; };
struct stack { struct node *top; };

int take(atomic_int *p, struct stack *s) {
    (void)s;
    return atomic_exchange(p, 0);
}

int twice(atomic_int *p, struct stack *s) {
    return take(p, s);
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

resource linked(s: struct stack*) {
    owns s->top;
    owns chain(s->top);
}

resource contents(s: struct stack*) {
    owns linked(s);
}

resource spin(p: void*, s: struct stack*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of contents(s);
}

int32 take(atomic_int* p, struct stack* s) {
    shares spin(p, s) as guard;
    produces (result) of contents(s);
    ensures result == 0 or result == 1;
} by {
    step();
    with(guard) { step(atomic_exchange, { c: guard.c }); }
    step();
    close();
}

int32 twice(atomic_int* p, struct stack* s) {
    shares spin(p, s) as guard;
    owns s->top;
    produces (result) of contents(s);
} by {
    step(take, { guard: guard });
    step();
    close();
}
```

```expect
fail: a shared call cannot produce memory still held by its caller
```
