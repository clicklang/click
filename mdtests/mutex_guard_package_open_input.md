# A visible guard does not supply a folded input

`use` has opened the acquisition and established `held(mu)`. The call to
`release` still requires the wrapper it declares as an input.

```c filename=mutex_guard_package_open_input.c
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
verifying "mutex_guard_package_open_input.c";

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
    step(release, { access: permission });
    step();
    close();
}
```

```expect
fail: missing resource fact `owns holding(mu)`
```
