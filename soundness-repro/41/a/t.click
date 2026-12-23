target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource counter_state(counter: struct counter*) {
    field value: uint32;
    owns counter->value;
    fact counter->value == value;
}
void* observer(void* argument) {
    owns access: mutex_use(&(argument as (struct counter *))->mu, counter_state(argument as (struct counter *)));
    owns (argument as (struct counter *))->seen;
    requires (argument as (struct counter *))->value == 100;
    ensures (argument as (struct counter *))->seen == 100;
} by {
    step();
    step();
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    unfold(state);
    step();
    let restored = fold(counter_state(counter), { value: counter->value });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step();
    close();
}
void* increment(void* argument) {
    owns access: mutex_use(&(argument as (struct counter *))->mu, counter_state(argument as (struct counter *)));
} by {
    step();
    step();
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    unfold(state);
    step();
    let restored = fold(counter_state(counter), { value: counter->value });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step();
    close();
}
uint32 run(struct counter* counter) {
    owns counter->mu;
    requires aligned(&counter->mu, 8);
    owns counter->value;
    owns counter->seen;
    ensures result == 100;
} by {
    step();
    step();
    step();
    let initial = fold(counter_state(counter), { value: counter->value });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: initial });
    step();
    branch {
        true => {
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(initial);
            step();
            close();
        }
        false => {}
    }
    step();
    branch {
        true => {
            step();
            step(pthread_mutex_destroy, { lifetime: lifetime });
            unfold(initial);
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(initial);
    step();
    close();
}
