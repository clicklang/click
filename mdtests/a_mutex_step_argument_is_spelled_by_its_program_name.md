# A mutex step's argument is spelled by its program name

`let { lifetime: a } = step(pthread_mutex_init, { state: initial })` takes the
call's arguments from the frontier. The mutex it initializes is `&c->mu`, and
`c` is the pointer `pick` returned, which only the C local `c` holds.

The parser used to bind the runtime contract's parameters under hidden names,
`a.mutex` and `a.attributes`, and the step bound those names to the call's
arguments. The raiser picked the smallest name that held a value, so it
spelled `have c == counter` as `a.mutex == counter`. A mutex authority has no
fields, so that spelling could not be read back. The step now binds no names
for its arguments, and the raiser spells the value `c`.

`src/surface/tests/contract_tests.rs` checks the raised spelling.

```c filename=mutex_from_call.c
#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; };

struct counter *pick(struct counter *counter) {
    return counter;
}

void initialize(struct counter *counter) {
    struct counter *c = pick(counter);
    pthread_mutex_init(&c->mu, 0);
    pthread_mutex_destroy(&c->mu);
}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";

resource counter_state(counter: struct counter*) {
    field value: int32;
    owns counter->value;
    fact counter->value == value;
}

verifying "mutex_from_call.c";

struct counter *pick(struct counter *counter) {
    ensures result == counter;
}

void initialize(struct counter *counter) {
    owns counter->mu;
    requires aligned(&counter->mu, 8);
    owns initial: counter_state(counter);
} by {
    step_until(call(pthread_mutex_init, 0).entry);
    let { lifetime: a } = step(pthread_mutex_init, { state: initial });
    have c == counter;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
