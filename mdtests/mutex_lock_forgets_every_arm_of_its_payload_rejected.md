# A lock forgets memory another arm of the payload may cover

The mutex protects `c->a` when `c->tag` is zero and `c->b` otherwise. The tag
is protected too, so another thread may have switched it and written `c->b`
before the lock. What the contract says of the tag at entry must not choose
which memory the lock forgets.

```c filename=mutex_lock_forgets_every_arm_of_its_payload_rejected.c
#include <pthread.h>
struct sel { pthread_mutex_t mu; int a; int b; int tag; };
int read_second(struct sel *c) {
    int r = 5;
    pthread_mutex_lock(&c->mu);
    if (c->tag != 0) {
        r = c->b;
        pthread_mutex_unlock(&c->mu);
        return r;
    }
    pthread_mutex_unlock(&c->mu);
    return 5;
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_lock_forgets_every_arm_of_its_payload_rejected.c";
resource first(c: struct sel*, tag: int32) {
    if tag == 0 {
        owns c->a;
    }
}
resource second(c: struct sel*, tag: int32) {
    if tag != 0 {
        owns c->b;
    }
}
resource selected(c: struct sel*) {
    field unit: int32;
    owns c->tag;
    fact unit == 0;
    owns first(c, c->tag);
    owns second(c, c->tag);
}
int32 read_second(struct sel* c) {
    owns access: mutex_use(&c->mu, selected(c));
    requires c->tag == 0;
    requires c->b == 5;
    ensures result == 5;
} by {
    step();
    step();
    let { guard: g, state: s } = step(pthread_mutex_lock, { access: access });
    unfold(s);
    branch {
        true => {
            unfold(second(c, c->tag));
            step();
            fold(second(c, c->tag));
            let next = fold(selected(c), { unit: 0 });
            step(pthread_mutex_unlock, { access: access, guard: g, state: next });
            step();
            close();
        }
        false => {
        }
    }
    let next = fold(selected(c), { unit: 0 });
    step(pthread_mutex_unlock, { access: access, guard: g, state: next });
    step();
    close();
}
```

```expect
fail: result == 5
```
