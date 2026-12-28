# Collect a worker result and transfer a guard in one call

The worker borrows the same mutex that the collector locks after joining.
The collecting helper leaves its use unnamed. The returned guard must
unlock with the caller's original proof name whether the caller gets an
input share or a lifetime back. The last caller takes the
lock itself and passes both its guard and its completion to one helper.

```c filename=mutex_guard_collect_worker.c
#include <pthread.h>
struct cell { pthread_mutex_t mu; int value; };
void *worker(void *arg) {
    struct cell *c = arg;
    c->value = 17;
    return arg;
}
void finish_and_take(pthread_mutex_t *mu, pthread_t h) {
    pthread_join(h, 0);
    pthread_mutex_lock(mu);
}
int with_share(struct cell *c) {
    pthread_t h;
    if (pthread_create(&h, 0, worker, c) != 0) return 0;
    finish_and_take(&c->mu, h);
    pthread_mutex_unlock(&c->mu);
    return c->value;
}

int run(struct cell *c) {
    pthread_t h;
    pthread_mutex_init(&c->mu, 0);
    if (pthread_create(&h, 0, worker, c) != 0) {
        pthread_mutex_destroy(&c->mu);
        return 0;
    }
    finish_and_take(&c->mu, h);
    pthread_mutex_unlock(&c->mu);
    pthread_mutex_destroy(&c->mu);
    return c->value;
}

void finish_and_release(pthread_mutex_t *mu, pthread_t h) {
    pthread_mutex_unlock(mu);
    pthread_join(h, 0);
}

int release_before_join(struct cell *c) {
    pthread_t h;
    pthread_mutex_init(&c->mu, 0);
    if (pthread_create(&h, 0, worker, c) != 0) {
        pthread_mutex_destroy(&c->mu);
        return 0;
    }
    pthread_mutex_lock(&c->mu);
    finish_and_release(&c->mu, h);
    pthread_mutex_destroy(&c->mu);
    return c->value;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_collect_worker.c";

void *worker(void *arg) {
    owns (arg as (struct cell *))->value;
    owns mutex_use(&(arg as (struct cell *))->mu);
    ensures (arg as (struct cell *))->value == 17;
    ensures result == arg;
}

void finish_and_take(pthread_mutex_t *mu, pthread_t h) {
    consumes job: completion(h);
    owns mutex_use(mu);
    produces hold: mutex_guard(mu);
} by {
    step(pthread_join, { child: job });
    step();
    step();
    close();
}

int with_share(struct cell *c) {
    owns c->value;
    owns use: mutex_use(&c->mu);
    ensures result == 0 or result == 17;
} by {
    step();
    let { child: writing } = step(pthread_create);
    branch { true => { step(); close(); } false => {} }
    let { hold: g } = step(finish_and_take, { job: writing });
    have call(finish_and_take, 0).completion.result == c by close();
    step(pthread_mutex_unlock, { guard: g, access: use });
    step();
    close();
}

int run(struct cell *c) {
    owns c->value;
    owns c->mu;
    requires aligned(&c->mu, 8);
    ensures result == 0 or result == 17;
} by {
    step();
    let { lifetime: use } = step(pthread_mutex_init);
    let { child: writing } = step(pthread_create);
    branch {
        true => {
            step(pthread_mutex_destroy, { lifetime: use });
            step();
            close();
        }
        false => {}
    }
    let { hold: g } = step(finish_and_take, { job: writing });
    have call(finish_and_take, 0).completion.result == c by close();
    step(pthread_mutex_unlock, { guard: g, access: use });
    step(pthread_mutex_destroy, { lifetime: use });
    step();
    close();
}

void finish_and_release(pthread_mutex_t *mu, pthread_t h) {
    consumes job: completion(h);
    owns access: mutex_use(mu);
    consumes hold: mutex_guard(mu);
} by {
    step(pthread_mutex_unlock, { access: access, guard: hold });
    step(pthread_join, { child: job });
    step();
    close();
}

int release_before_join(struct cell *c) {
    owns c->value;
    owns c->mu;
    requires aligned(&c->mu, 8);
    ensures result == 0 or result == 17;
} by {
    step();
    let { lifetime: use } = step(pthread_mutex_init);
    let { child: writing } = step(pthread_create);
    branch {
        true => {
            step(pthread_mutex_destroy, { lifetime: use });
            step();
            close();
        }
        false => {}
    }
    let { guard: g } = step(pthread_mutex_lock, { access: use });
    step(finish_and_release, { access: use, hold: g, job: writing });
    have call(finish_and_release, 0).completion.result == c by close();
    step(pthread_mutex_destroy, { lifetime: use });
    step();
    close();
}
```

```expect
pass
```
