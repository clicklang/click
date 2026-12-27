# A call keeps an owned cell beside a payload whose place is read from memory

The mutex protects `c->p` and what it points to, so a call that may lock can
write anywhere the caller does not own. `use_set9` owns `c->b`.

```c filename=mutex_call_keeps_an_owned_cell_beside_a_payload_pointer.c
#include <pthread.h>
struct hold { pthread_mutex_t mu; int a; int b; int *p; };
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
verifying "mutex_call_keeps_an_owned_cell_beside_a_payload_pointer.c";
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
    owns c->b;
    requires c->p == &c->a;
    ensures c->b == old(c->b);
} by {
    step(set9, { access: access });
    step();
    close();
}
```

```expect
pass
```
