target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "mutex_counter.c";

authorized resource credit(counter: struct mutex_counter*) {}

resource counter_control(counter: struct mutex_counter*) {
    field left: int32;
    owns counter->value;
    owns authority(credit(counter));
    fact left == count(credit(counter));
    fact (counter->value == 0u32 and left == 2) or
         (counter->value == 1u32 and left == 1) or
         (counter->value == 2u32 and left == 0);
}

void* increment_counter(void* argument) {
    owns access: mutex_use(
        &(argument as (struct mutex_counter *))->mutex,
        counter_control(argument as (struct mutex_counter *))
    );
    consumes credit(argument as (struct mutex_counter *));
    ensures result == 0;
} by {
    step();
    step();
    let { guard: guard, state: state } = step(
        pthread_mutex_lock, { access: access }
    );
    let { left: n } = unfold(state);
    have 1 <= count(credit(counter));
    have n == count(credit(counter));
    have 1 <= n;
    if counter->value == 0u32 {
        have n == 2;
        have count(credit(counter)) == 2;
        destroy(credit(counter));
        have count(credit(counter)) == 1;
        step();
        have counter->value == 1u32;
        let restored = fold(counter_control(counter), { left: 1 });
        step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
        step();
        close();
    } else {
        have counter->value == 1u32;
        have n == 1;
        have count(credit(counter)) == 1;
        destroy(credit(counter));
        have count(credit(counter)) == 0;
        step();
        have counter->value == 2u32;
        let restored = fold(counter_control(counter), { left: 0 });
        step(pthread_mutex_unlock, { access: access, guard: guard, state: restored });
        step();
        close();
    }
}

int32 increment_twice(struct mutex_counter* counter) {
    owns counter->mutex;
    requires aligned(&counter->mutex, 8);
    owns counter->value;
    owns authority(credit(counter));
    requires count(credit(counter)) == 0;
    ensures result == 0 or result == 1;
    ensures result == 0 or counter->value == 2u32;
    ensures count(credit(counter)) == 0;
    ensures result == 1 or counter->value == 0u32 or counter->value == 1u32;
} by {
    step();
    step();
    step();
    create(credit(counter));
    create(credit(counter));
    have count(credit(counter)) == 2;
    have counter->value == 0u32;
    let state = fold(counter_control(counter), { left: 2 });
    let { lifetime: lifetime } = step(pthread_mutex_init, { state: state });
    branch {
        true => {
            let { left: n } = unfold(state);
            have count(credit(counter)) == 2;
            have n == 2;
            have counter->value == 0u32;
            destroy(credit(counter));
            destroy(credit(counter));
            step();
            close();
        }
        false => {}
    }
    step();
    branch {
        true => {
            step(pthread_mutex_destroy, { lifetime: lifetime });
            let { left: n } = unfold(state);
            have count(credit(counter)) == 2;
            have n == 2;
            have counter->value == 0u32;
            destroy(credit(counter));
            destroy(credit(counter));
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
            let { left: n } = unfold(state);
            have count(credit(counter)) == 1;
            have n == 1;
            have counter->value == 1u32;
            destroy(credit(counter));
            step();
            close();
        }
        false => {}
    }
    step();
    step();
    step(pthread_mutex_destroy, { lifetime: lifetime });
    let { left: n } = unfold(state);
    have count(credit(counter)) == 0;
    have n == 0;
    have counter->value == 2u32;
    step();
    close();
}
