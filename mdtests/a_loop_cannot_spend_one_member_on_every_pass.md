# A loop cannot spend one member on every pass

`many` holds one member and calls `release`, which spends one, three times. The
authority stays inside the mutex, so `many` never observes the count. If the
back edge did not notice that the member is gone, `many` would return it to
`run`, and `run` would prove it returns 1. Compiled and run, `run` returns -2.
The accepted loop, whose helper returns the member, is
`mdtests/a_loop_lends_one_member_on_every_pass.md`.

```c filename=a_loop_cannot_spend_one_member_on_every_pass.c
#include <pthread.h>
#include <stdlib.h>
struct object { pthread_mutex_t mu; int refs; };
void release(struct object *obj) {
    pthread_mutex_lock(&obj->mu);
    obj->refs = obj->refs - 1;
    pthread_mutex_unlock(&obj->mu);
}
void many(struct object *obj) {
    int i;
    i = 0;
    while (i < 3) {
        release(obj);
        i = i + 1;
    }
}
int run(void) {
    struct object *obj = malloc(sizeof(struct object));
    if (obj == 0) return -1;
    obj->refs = 1;
    pthread_mutex_init(&obj->mu, 0);
    many(obj);
    pthread_mutex_destroy(&obj->mu);
    int left = obj->refs;
    free(obj);
    return left;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "a_loop_cannot_spend_one_member_on_every_pass.c";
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
void many(struct object *obj) {
    owns access: mutex_use(&obj->mu, control(obj));
    owns reference(obj);
} by {
    step();
    step();
    loop {
        decreases 3 - i;
        invariant 0 <= i and i <= 3;
        maintain by {
            step(release, { access: access });
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
int32 run() {
    ensures result == -1 or result == 1;
} by {
    step();
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    create(authority(reference(obj)));
    create(reference(obj));
    let control = fold(control(obj), { refs: 1 });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: control });
    step(many, { access: lifetime });
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(control);
    have count(reference(obj)) == 1;
    have obj->refs == 1;
    step();
    step();
    destroy(reference(obj));
    destroy(authority(reference(obj)));
    step();
    step();
    close();
}
```

```expect
fail: loop state join changes resource ownership, counted resource populations
```
