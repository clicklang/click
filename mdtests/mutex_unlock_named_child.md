# A verified unlock returns a resource with a named child

The worker in `mutex_protected_named_child.md` calls the runtime directly.
Here the same worker hands both fields back through a verified function.

```c filename=mutex_unlock_named_child.c
#include <pthread.h>
struct pair { pthread_mutex_t mu; int a; int b; };
void put_back(struct pair *p) { pthread_mutex_unlock(&p->mu); }
void copy_across(struct pair *p) {
    pthread_mutex_lock(&p->mu);
    p->b = p->a;
    put_back(p);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_unlock_named_child.c";
resource cell(p: struct pair*) {
    field v: int32;
    owns p->b;
    fact p->b == v;
}
resource pair_state(p: struct pair*) {
    field a: int32;
    field b: int32;
    owns p->a;
    owns second: cell(p);
    fact p->a == a;
    fact second.v == b;
}
void put_back(struct pair *p) {
    owns access: mutex_use(&p->mu, pair_state(p));
    consumes guard: mutex_guard(&p->mu);
    consumes state: pair_state(p);
} by {
    step(pthread_mutex_unlock, { access: access, guard: guard, state: state });
    step();
    close();
}
void copy_across(struct pair *p) {
    owns access: mutex_use(&p->mu, pair_state(p));
} by {
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    let { a: a, b: b, second: second } = unfold(state);
    unfold(second);
    step();
    let copied = fold(cell(p), { v: p->b });
    let restored = fold(pair_state(p), { a: p->a, b: p->b, second: copied });
    step(put_back, { access: access, guard: guard, state: restored });
    step();
    close();
}
```

```expect
pass
```
