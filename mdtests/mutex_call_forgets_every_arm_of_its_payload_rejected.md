# A call forgets memory another arm of the payload may cover

The caller's `mutex_use` protects `c->a` or `c->b`, as the protected `c->tag`
says. `bump` may find the tag switched and write `c->b`, whatever the tag was
when `use_bump` was called.

```c filename=mutex_call_forgets_every_arm_of_its_payload_rejected.c
#include <pthread.h>
struct sel { pthread_mutex_t mu; int a; int b; int tag; };
void bump(struct sel *c) {
    pthread_mutex_lock(&c->mu);
    if (c->tag != 0) {
        c->b = 9;
        pthread_mutex_unlock(&c->mu);
        return;
    }
    pthread_mutex_unlock(&c->mu);
}
void use_bump(struct sel *c) {
    bump(c);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_call_forgets_every_arm_of_its_payload_rejected.c";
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
void bump(struct sel* c) {
    owns access: mutex_use(&c->mu, selected(c));
} by {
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
void use_bump(struct sel* c) {
    owns access: mutex_use(&c->mu, selected(c));
    requires c->tag == 0;
    ensures c->b == old(c->b);
} by {
    step(bump, { access: access });
    step();
    close();
}
```

```expect
fail: c->b == old(c->b)
```
