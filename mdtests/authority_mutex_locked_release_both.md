# Two controls of the same family change independent populations

Each call to `release` enters one population. The outer call accounts for
both deaths and returns the ticket from an ordinary folded resource.
Neither anchor can account for the other's death.

```c filename=authority_mutex_locked_release_both.c
#include <pthread.h>
struct object { pthread_mutex_t mu; int refs; };
void release(struct object *obj) {
    pthread_mutex_lock(&obj->mu);
    obj->refs = obj->refs - 1;
    pthread_mutex_unlock(&obj->mu);
}
void release_both(struct object *a, struct object *b) {
    release(a);
    release(b);
}
void run(struct object *a, struct object *b) {
    release_both(a, b);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "authority_mutex_locked_release_both.c";
abstract resource ticket();
resource envelope() { owns ticket(); }
authorized resource reference(obj: struct object*) {}
resource control(obj: struct object*) {
    field refs: int32;
    owns obj->refs;
    owns authority(reference(obj));
    fact obj->refs == refs;
    fact refs == count(reference(obj));
}
void release(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
    consumes reference(obj);
} by {
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    unfold(state);
    destroy(reference(obj));
    step();
    let restored = fold(control(obj), { refs: obj->refs });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step();
    close();
}
void release_both(struct object *a, struct object *b) {
    owns left: mutex_use(&a->mu, control(a));
    owns right: mutex_use(&b->mu, control(b));
    consumes reference(a);
    consumes envelope();
    consumes reference(b);
    produces ticket();
} by {
    unfold(envelope());
    step(release, { access: left });
    step(release, { access: right });
    step();
    close();
}
void run(struct object *a, struct object *b) {
    owns left: mutex_use(&a->mu, control(a));
    owns right: mutex_use(&b->mu, control(b));
    consumes reference(a);
    consumes reference(b);
    owns ticket();
} by {
    fold(envelope());
    step(release_both, { left: left, right: right });
    step();
    close();
}
```

```expect
pass
```
