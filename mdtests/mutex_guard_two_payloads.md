# Two guards carry independent projected types in one call

Both deposits use the same resource family. The clauses deliberately name
the two permissions and return their payloads in different orders.
Renewing the first guard replaces its payload while the second stays held.

```c filename=mutex_guard_two_payloads.c
#include <pthread.h>
struct pair { pthread_mutex_t a; pthread_mutex_t b; int left; int right; };
void take(struct pair *p) {
    pthread_mutex_lock(&p->a);
    pthread_mutex_lock(&p->b);
}
void give(struct pair *p) {
    pthread_mutex_unlock(&p->b);
    pthread_mutex_unlock(&p->a);
}
void renew(pthread_mutex_t *mu) {
    pthread_mutex_unlock(mu);
    pthread_mutex_lock(mu);
}
void copy(struct pair *p) {
    take(p);
    renew(&p->a);
    p->right = p->left;
    give(p);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_guard_two_payloads.c";

resource cell(slot: int32*) {
    field value: int32;
    owns *slot;
    fact *slot == value;
}

void take(struct pair *p) {
    requires defined(&p->b);
    owns second: mutex_use(&p->b);
    owns first: mutex_use(&p->a);
    produces ga: mutex_guard(&p->a);
    produces gb: mutex_guard(&p->b);
    produces y: type_of(second.payload);
    produces x: type_of(first.payload);
} by {
    step();
    step();
    step();
    close();
}

void give(struct pair *p) {
    requires defined(&p->b);
    owns first: mutex_use(&p->a);
    consumes gb: mutex_guard(&p->b);
    owns second: mutex_use(&p->b);
    consumes x: type_of(first.payload);
    consumes y: type_of(second.payload);
    consumes ga: mutex_guard(&p->a);
} by {
    step();
    step();
    step();
    close();
}

void renew(pthread_mutex_t *mu) {
    owns share: mutex_use(mu);
    consumes old: mutex_guard(mu);
    consumes past: type_of(share.payload);
    produces fresh: mutex_guard(mu);
    produces now: type_of(share.payload);
} by {
    step();
    step();
    step();
    close();
}

void copy(struct pair *p) {
    requires defined(&p->b);
    owns a: mutex_use(&p->a, cell(&p->left));
    owns b: mutex_use(&p->b, cell(&p->right));
} by {
    let { ga: g, gb: h, x: x, y: y } = step(take, { first: a, second: b });
    let { fresh: g2, now: x2 } = step(renew, { share: a, old: g, past: x });
    unfold(x2);
    unfold(y);
    step();
    let old_left = fold(cell(&p->left), { value: p->left });
    let new_right = fold(cell(&p->right), { value: p->right });
    step(give, { first: a, second: b, x: old_left, y: new_right, ga: g2, gb: h });
    step();
    close();
}
```

```expect
pass
```
