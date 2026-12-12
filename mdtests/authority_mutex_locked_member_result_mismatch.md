# A locked helper cannot return a member of a different population

```c filename=locked.c
#include <pthread.h>
struct object { pthread_mutex_t mu; };

struct object *issue(struct object *obj, struct object *other) {
    pthread_mutex_lock(&obj->mu);
    pthread_mutex_unlock(&obj->mu);
    return other;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "locked.c";
authorized resource reference(obj: struct object*) {}
authorized resource permit(obj: struct object*) {}
resource control(obj: struct object*) {
    field refs: int32;
    owns authority(reference(obj));
    owns authority(permit(obj));
    fact refs == count(reference(obj));
    fact count(reference(obj)) + count(permit(obj)) == 1;
}
struct object *issue(struct object *obj, struct object *other) {
    owns access: mutex_use(&obj->mu, control(obj));
    consumes permit(obj);
    produces reference(result);
} by {
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    let { refs: refs } = unfold(state);
    have count(permit(obj)) >= 1;
    have count(reference(obj)) == 0;
    destroy(permit(obj));
    create(reference(obj));
    let restored = fold(control(obj), { refs: 1 });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step();
}
```

```expect
fail: Requires produces reference(result)
```
