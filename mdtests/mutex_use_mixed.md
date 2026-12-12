# Mutex use composes with memory ownership and stable views

```c filename=mutex_use_mixed.c
#include <pthread.h>
struct holder { int prefix; pthread_mutex_t mu; };
void inner(struct holder *holder, int *out, int *value) { *out = *value; }
void outer(struct holder *holder, int *out, int *value) { inner(holder, out, value); }
int run(struct holder *holder, int *out, int *value) {
    pthread_mutex_init(&holder->mu, 0);
    outer(holder, out, value);
    outer(holder, out, value);
    pthread_mutex_destroy(&holder->mu);
    return *out;
}
```

```click
import click::separation;
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_use_mixed.c";
void inner(struct holder *holder, int32 *out, int32 *value) {
    owns mutex_use(&holder->mu);
    owns out[0..1];
    views value[0..1];
    requires separate(memory(out[0..1]), memory(holder->mu));
    ensures *out == *value;
}
void outer(struct holder *holder, int32 *out, int32 *value) {
    owns mutex_live(&holder->mu);
    owns out[0..1];
    views value[0..1];
    requires separate(memory(out[0..1]), memory(holder->mu));
    requires separate(memory(((&holder->mu) as (uint8 *))[0..40]), memory(value[0..1]));
    ensures *out == *value;
} by {
    step() {
        requires separate(memory(((&holder->mu) as (uint8 *))[0..40]), memory(value[0..1])) by { close(); }
    }
}
int32 run(struct holder *holder, int32 *out, int32 *value) {
    owns holder->mu;
    owns out[0..1];
    views value[0..1];
    requires separate(memory(out[0..1]), memory(holder->mu));
    requires separate(memory(((&holder->mu) as (uint8 *))[0..40]), memory(value[0..1]));
    requires aligned(&holder->mu, 8);
    ensures result == *value;
} by {
    step() by { close(); }
    step();
    step();
    step() by { close(); }
    have contains((at(statement(1).entry, mutex_live(&holder->mu)) * memory(out[0..1])),
                  statement(1).footprint) by close();
    have contains(memory(((&holder->mu) as (uint8 *))[0..40]),
                  statement(3).footprint) by close();
    have contains(memory(holder->mu),
                  memory(((&holder->mu) as (uint8 *))[0..40])) by close();
    have contains(memory(holder->mu), statement(3).footprint) by {
        apply(separation::contains_trans(memory(holder->mu),
                                          memory(((&holder->mu) as (uint8 *))[0..40]),
                                          statement(3).footprint));
    }
    have separate(memory(out[0..1]), statement(3).footprint) by {
        apply(separation::contains_refl(memory(out[0..1])));
        apply(separation::separate_restrict(memory(out[0..1]), memory(holder->mu),
                                            memory(out[0..1]), statement(3).footprint));
    }
    have *out == at(statement(3).entry, *out) by {
        preserve(memory(out[0..1]), statement(3));
    }
    step();
}
```

```expect
pass
```
