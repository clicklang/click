target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource counter_state(counter: struct counter*) {
    field value: uint32;
    owns counter->value;
    fact counter->value == value;
}
void set7(struct counter* counter) {
    owns access: mutex_use(&counter->mu, counter_state(counter));
} by {
    let { guard: guard, state: state } = step(pthread_mutex_lock, { access: access });
    unfold(state);
    step();
    let restored = fold(counter_state(counter), { value: counter->value });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
    step_until(function.exit); close();
}
void outer(struct counter* counter) {
    owns access: mutex_use(&counter->mu, counter_state(counter));
    requires counter->value == 100;
    ensures counter->value == 100;
} by { step(set7, { access: access }); step_until(function.exit); close(); }
uint32 run(struct counter* counter) {
    owns counter->mu;
    requires aligned(&counter->mu, 8);
    owns counter->value;
    ensures result == 100;
} by {
    step();
    let initial = fold(counter_state(counter), { value: counter->value });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: initial });
    step(outer, { access: lifetime });
    step(pthread_mutex_destroy, { lifetime: lifetime });
    unfold(initial);
    step();
    close();
}
