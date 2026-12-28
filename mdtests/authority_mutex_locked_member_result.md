# A locked helper can identify its produced member by the returned pointer

`issue` exchanges a permit for a reference under the mutex. The call uses
the returned pointer to identify the birth. The `relay` wrapper forwards
the same claim using only its typed use. After destroying the mutex, the
creator must have both the reference and the new population totals.

```c filename=locked.c
#include <pthread.h>
struct object { pthread_mutex_t mu; };

struct object *issue(struct object *obj) {
    pthread_mutex_lock(&obj->mu);
    pthread_mutex_unlock(&obj->mu);
    return obj;
}
struct object *relay(struct object *obj) {
    return issue(obj);
}
int run(void) {
    struct object *p = malloc(sizeof(struct object));
    if (p == 0) return -1;
    pthread_mutex_init(&p->mu, 0);
    struct object *q = issue(p);
    pthread_mutex_destroy(&p->mu);
    free(q);
    return 0;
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
struct object *issue(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
    consumes permit(obj);
    produces reference(result);
    ensures result == obj;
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
    close();
}
struct object *relay(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
    consumes permit(obj);
    produces reference(result);
    ensures result == obj;
} by {
    step(issue, { access: access });
    step_until(function.exit);
}
int32 run() {
    ensures result == -1 or result == 0;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    create(authority(reference(p)));
    create(authority(permit(p)));
    create(permit(p));
    let control = fold(control(p), { refs: 0 });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: control });
    step();
    step(issue, { access: lifetime });
    step();
    have q == p;
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(control);
    have count(permit(p)) == 0;
    have count(reference(p)) == 1;
    destroy(reference(p));
    destroy(authority(reference(p)));
    destroy(authority(permit(p)));
    step();
    step();
    close();
}
```

```expect
pass
```
