# A second typed lock acquires a new population total

The same authority comes back after release. Each observation refers to
the total when its own lock returned. The proof can still name the first
observation while the second guard is held.

```c filename=authority_mutex_locked_reacquire.c
#include <pthread.h>
struct object { pthread_mutex_t mu; int refs; };
void twice(struct object *obj) {
    pthread_mutex_lock(&obj->mu);
    pthread_mutex_unlock(&obj->mu);
    pthread_mutex_lock(&obj->mu);
    pthread_mutex_unlock(&obj->mu);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "authority_mutex_locked_reacquire.c";
authorized resource reference(obj: struct object*) {}
resource control(obj: struct object*) {
    field refs: int32;
    owns obj->refs;
    owns authority(reference(obj));
    fact obj->refs == refs;
    fact refs == count(reference(obj));
}
void twice(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
} by {
    let { guard: first, state: entered } = step(pthread_mutex_lock, { access: access });
    have count(reference(obj)) == at(statement(0).exit, count(reference(obj))) by close();
    step(pthread_mutex_unlock, { access: access, guard: first, state: entered });
    let { guard: second, state: reentered } = step(pthread_mutex_lock, { access: access });
    have count(reference(obj)) == at(statement(2).exit, count(reference(obj))) by close();
    step(pthread_mutex_unlock, { access: access, guard: second, state: reentered });
    step();
    close();
}
```

```expect
pass
```
