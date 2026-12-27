# A call that may lock keeps every element of an owned array

The mutex protects `c->p` and what it points to, so `set9` can write anywhere
the caller does not own or view. The caller owns `c->items[0..4]` and views
`c->seen[0..4]`; the elements after the first keep their values too.
[mutex_call_forgets_an_element_beside_an_owned_array_rejected.md](mutex_call_forgets_an_element_beside_an_owned_array_rejected.md)
is the refusal.

```c filename=keep.c
#include <pthread.h>
struct hold { pthread_mutex_t mu; int *p; int items[4]; int seen[4]; };
void set9(struct hold *c) {
    pthread_mutex_lock(&c->mu);
    *c->p = 9;
    pthread_mutex_unlock(&c->mu);
}
void use_set9(struct hold *c) {
    set9(c);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "keep.c";
resource cell(p: int32*) {
    field value: int32;
    owns *p;
    fact *p == value;
}
resource pointed(c: struct hold*) {
    field value: int32;
    owns c->p;
    owns target: cell(c->p);
    fact target.value == value;
}
void set9(struct hold* c) {
    owns access: mutex_use(&c->mu, pointed(c));
} by {
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    unfold(s.target);
    step();
    let target = fold(cell(c->p), { value: 9 });
    let next = fold(pointed(c), { value: 9, target: target });
    step(pthread_mutex_unlock, { access: access, guard: g, state: next });
    step();
    close();
}
void use_set9(struct hold* c) {
    owns access: mutex_use(&c->mu, pointed(c));
    owns c->items[0..4];
    views c->seen[0..4];
    ensures c->items[1] == old(c->items[1]);
    ensures c->items[3] == old(c->items[3]);
    ensures c->seen[2] == old(c->seen[2]);
} by {
    step(set9, { access: access });
    step();
    close();
}
```

```expect
pass
```
