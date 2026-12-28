# Guard transfers compose with a view and another loan

The handoff takes an unnamed loan on the third mutex. The caller uses
its original name to lock that mutex and reads the unchanged field.

```c filename=mutex_guard_handoff.c
#include <pthread.h>
struct locks { pthread_mutex_t a; pthread_mutex_t b; pthread_mutex_t c; int hint; };
void relock(struct locks *p) {
    pthread_mutex_unlock(&p->a);
    pthread_mutex_lock(&p->a);
}
void handoff(struct locks *p) {
    pthread_mutex_unlock(&p->a);
    pthread_mutex_lock(&p->b);
}
int use(struct locks *p) {
    pthread_mutex_lock(&p->a);
    relock(p);
    handoff(p);
    pthread_mutex_unlock(&p->b);
    pthread_mutex_lock(&p->c);
    pthread_mutex_unlock(&p->c);
    return p->hint;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_handoff.c";

void relock(struct locks *p) {
    owns a: mutex_use(&p->a);
    consumes before: mutex_guard(&p->a);
    produces after: mutex_guard(&p->a);
} by {
    step();
    step();
    step();
    close();
}

void handoff(struct locks *p) {
    requires defined(&p->b);
    views p->hint;
    owns mutex_use(&p->c);
    owns next: mutex_use(&p->b);
    consumes old_guard: mutex_guard(&p->a);
    produces new_guard: mutex_guard(&p->b);
    owns prior: mutex_use(&p->a);
} by {
    step();
    step();
    step();
    close();
}

int32 use(struct locks *p) {
    requires defined(&p->b);
    requires defined(&p->c);
    owns p->hint;
    owns a: mutex_use(&p->a);
    owns b: mutex_use(&p->b);
    owns c: mutex_use(&p->c);
    ensures result == old(p->hint);
} by {
    let { guard: first } = step(pthread_mutex_lock, { access: a });
    let { after: replacement } = step(relock, { a: a, before: first });
    let { new_guard: last } = step(handoff, { prior: a, next: b, old_guard: replacement });
    step(pthread_mutex_unlock, { access: b, guard: last });
    let { guard: third } = step(pthread_mutex_lock, { access: c });
    step(pthread_mutex_unlock, { access: c, guard: third });
    step();
    close();
}
```

```expect
pass
```
