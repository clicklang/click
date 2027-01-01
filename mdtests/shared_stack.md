# A spinlock protects a linked stack

Only the head pointer has a fixed address. Push adds a node to the
protected chain. Pop transfers the first node back to its caller, if
there was one. Neither operation traverses the rest of the list.

```c filename=stack.c
#include <stdatomic.h>

struct node { struct node *next; };
struct stack { struct node *top; };

void lock(atomic_int *p, struct stack *s) {
    (void)s;
    while (!atomic_exchange(p, 0)) {}
}

void unlock(atomic_int *p, struct stack *s) {
    (void)s;
    atomic_exchange(p, 1);
}

void push(atomic_int *p, struct stack *s, struct node *item) {
    lock(p, s);
    item->next = s->top;
    s->top = item;
    unlock(p, s);
}

struct node *pop(atomic_int *p, struct stack *s) {
    lock(p, s);
    struct node *item = s->top;
    if (item) {
        s->top = item->next;
    }
    unlock(p, s);
    return item;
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

resource detached(n: struct node*) {
    if n != 0 {
        owns n->next;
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

void lock(atomic_int* p, struct stack* s) diverges {
    shares spin(p, s) as guard;
    produces contents(s);
} by {
    step();
    loop diverges {
        shares spin(p, s) as guard;
        initialize by close();
        maintain by {
            with(guard) { step(atomic_exchange, { c: guard.c }); }
        }
    }
    step();
    close();
}

void unlock(atomic_int* p, struct stack* s) {
    shares spin(p, s) as guard;
    consumes contents(s);
} by {
    step();
    with(guard) { step(atomic_exchange, { c: guard.c }); }
    step();
    close();
}

void push(atomic_int* p, struct stack* s, struct node* item) diverges {
    requires item != 0;
    requires separate(memory(item->next), memory(s->top));
    shares spin(p, s) as guard;
    consumes item->next;
} by {
    step(lock, { guard: guard });
    unfold(contents(s));
    step();
    step();
    fold(chain(item));
    fold(contents(s));
    step(unlock, { guard: guard });
    step();
    close();
}

struct node* pop(atomic_int* p, struct stack* s) diverges {
    shares spin(p, s) as guard;
    produces detached(result);
} by {
    step(lock, { guard: guard });
    unfold(contents(s));
    step();
    step();
    have item == s->top;
    branch {
        true => {
            unfold(chain(item));
            have separate(memory(item->next), memory(s->top)) by close();
            step();
            fold(detached(item));
            fold(contents(s));
        }
        false => {
            fold(detached(item));
            fold(contents(s));
        }
    }
    step(unlock, { guard: guard });
    step();
    close();
}
```

```expect
pass
```
