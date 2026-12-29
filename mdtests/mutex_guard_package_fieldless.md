# A fieldless wrapper carries a guard through ordinary helper calls

The acquiring proof leaves the guard open. Its postcondition assembles
the fieldless resource. Both a helper borrowing a use and a caller lending
the initialized lifetime can pass that resource to `release`.

```c filename=mutex_guard_package_fieldless.c
#include <pthread.h>
void acquire(pthread_mutex_t *mu) { pthread_mutex_lock(mu); }
void release(pthread_mutex_t *mu) { pthread_mutex_unlock(mu); }
void use(pthread_mutex_t *mu) { acquire(mu); release(mu); }
void run(pthread_mutex_t *mu) {
    pthread_mutex_init(mu, 0);
    acquire(mu);
    release(mu);
    use(mu);
    pthread_mutex_destroy(mu);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_package_fieldless.c";

resource holding(m: void*) {
    owns mutex_guard(m);
}

void acquire(pthread_mutex_t *mu) {
    owns access: mutex_use(mu);
    produces holding(mu);
} by {
    step();
    step();
    close();
}
void release(pthread_mutex_t *mu) {
    owns access: mutex_use(mu);
    consumes holding(mu);
} by {
    unfold(holding(mu));
    step();
    step();
    close();
}
void use(pthread_mutex_t *mu) {
    owns permission: mutex_use(mu);
} by {
    step(acquire, { access: permission });
    unfold(holding(mu));
    have held(mu);
    fold(holding(mu));
    step(release, { access: permission });
    step();
    close();
}
void run(pthread_mutex_t *mu) {
    owns *mu;
    requires aligned(mu, 8);
} by {
    let { lifetime: lifetime } = step(pthread_mutex_init);
    step(acquire, { access: lifetime });
    step(release, { access: lifetime });
    step(use, { permission: lifetime });
    step(pthread_mutex_destroy, { lifetime: lifetime });
    step();
    close();
}
```

```expect
pass
```
