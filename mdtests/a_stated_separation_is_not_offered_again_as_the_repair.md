# A separation the contract states is not offered again as the repair

This is `mutex_use_mixed`'s program, which fails while the modeled
`pthread_mutex_destroy` records no resource bound for its storage write, so
`*out` is not carried across it. `run` already requires
`separate(memory(out[0..1]), memory(holder->mu))`, so the report does not ask
for it again: it says the separation is stated, that the history check does
not read stated facts, and names `close()` as the way to carry the read. When
the destroy step records its bound, this program verifies and this test
changes with `mutex_use_mixed`.

```c filename=stated_separation_repair.c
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
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "stated_separation_repair.c";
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
    step();
}
```

```expect
fail: `separate(memory(out[0..1]), memory(holder->mu))` is already stated, and this check does not read stated facts; prove the read unchanged across the step with `close()` after proving footprint separation.
```
