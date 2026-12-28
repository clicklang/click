# An unnamed guard accompanies a conditional output

The caller recovers the flag alongside the new guard, with no call
map. Unlock consumes the guard and writes the mutex bytes. Both are
separate from the flag, which keeps the value the helper stored.

```c filename=mutex_guard_ordinary_clauses.c
#include <pthread.h>
int clear_and_lock(pthread_mutex_t *mu, int *flag) {
    *flag = 0;
    return pthread_mutex_lock(mu);
}
void use(pthread_mutex_t *mu, int *flag) {
    clear_and_lock(mu, flag);
    pthread_mutex_unlock(mu);
}
```

```click
import click::separation;
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_ordinary_clauses.c";

int32 clear_and_lock(pthread_mutex_t *mu, int32 *flag) {
    requires flag != 0;
    requires separate(memory(mu[0..1]), memory(flag[0..1]));
    owns mutex_use(mu);
    consumes *flag;
    produces mutex_guard(mu);
    if flag != 0 { produces *flag; }
    ensures result == 0;
    ensures *flag == 0;
}
void use(pthread_mutex_t *mu, int32 *flag) {
    requires flag != 0;
    requires separate(memory(mu[0..1]), memory(flag[0..1]));
    owns mutex_use(mu);
    owns *flag;
    ensures *flag == 0;
} by {
    step();
    have *flag == 0 by close();
    have separate(mutex_guard(mu), memory(*flag)) by close();
    step();
    have contains(memory(mu[0..1]), memory((mu as (uint8 *))[0..40])) by close();
    have separate(memory((mu as (uint8 *))[0..40]), memory(*flag)) by {
        apply(separation::contains_refl(memory(*flag)));
        apply(separation::separate_restrict(memory(mu[0..1]), memory(*flag),
                                           memory((mu as (uint8 *))[0..40]), memory(*flag)));
        close();
    }
    have separate(statement(1).footprint, memory(*flag)) by close();
    have *flag == at(statement(0).effect, *flag) by close();
    have *flag == 0;
    step();
    close();
}
```

```expect
pass
```
