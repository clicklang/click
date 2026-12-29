# A single resource can carry guards for two different locks

Each child uses the same definition with a different address. The helpers
list their use permissions in opposite orders. The caller hands the package
directly from one helper to the other.

```c filename=mutex_guard_package_pair.c
#include <pthread.h>
struct locks { pthread_mutex_t first; pthread_mutex_t second; };
void take(struct locks *p) {
    pthread_mutex_lock(&p->first);
    pthread_mutex_lock(&p->second);
}
void give(struct locks *p) {
    pthread_mutex_unlock(&p->second);
    pthread_mutex_unlock(&p->first);
}
void run(struct locks *p) { take(p); give(p); }
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_package_pair.c";

resource held_lock(mu: void*) {
    field address: void*;
    owns mutex_guard(mu);
    fact address == mu;
}

resource both(obj: struct locks*) {
    field first_address: void*;
    field second_address: void*;
    owns one: held_lock(&obj->first);
    owns two: held_lock(&obj->second);
    fact one.address == first_address;
    fact two.address == second_address;
}

void take(struct locks *p) {
    requires defined(&p->second);
    owns b: mutex_use(&p->second);
    owns a: mutex_use(&p->first);
    produces pack: both(p);
} by {
    step();
    step();
    let first_held = fold(held_lock(&p->first), { address: (&p->first) as (void*) });
    let second_held = fold(held_lock(&p->second), { address: (&p->second) as (void*) });
    let pack = fold(both(p), {
        first_address: first_held.address, second_address: second_held.address,
        one: first_held, two: second_held
    });
    step();
    close();
}

void give(struct locks *p) {
    requires defined(&p->second);
    owns a: mutex_use(&p->first);
    consumes pack: both(p);
    owns b: mutex_use(&p->second);
} by {
    let {
        first_address: left, second_address: right,
        one: first_held, two: second_held
    } = unfold(pack);
    unfold(second_held);
    unfold(first_held);
    have left == (&p->first) as (void*);
    have right == (&p->second) as (void*);
    have held(&p->first);
    have held(&p->second);
    step();
    step();
    step();
    close();
}

void run(struct locks *p) {
    requires defined(&p->second);
    owns x: mutex_use(&p->first);
    owns y: mutex_use(&p->second);
} by {
    let { pack: held_pair } = step(take, { a: x, b: y });
    step(give, { pack: held_pair, a: x, b: y });
    step();
    close();
}
```

```expect
pass
```
