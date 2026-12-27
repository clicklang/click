# A call that may lock forgets an element beside an owned range

The caller owns `c->items[1..3]`. The protected pointer may reach `c->items[3]`,
so a call that may lock can write it.
[mutex_call_keeps_every_element_of_an_owned_array.md](mutex_call_keeps_every_element_of_an_owned_array.md)
is the control.

```c filename=keep.c
#include <pthread.h>
struct hold { pthread_mutex_t mu; int *p; int items[4]; };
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
    owns c->items[1..3];
    ensures c->items[3] == old(c->items[3]);
} by {
    step(set9, { access: access });
    step();
    close();
}
```

```expect
fail: c->items[3] == old(c->items[3])
```
