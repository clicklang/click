target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "counter.c";

resource payload(data: uint32*) {
    owns *data;
}

resource spin(p: void*, data: uint32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of payload(data);
}

void init(atomic_int* p, uint32* data) {
    consumes a: atomic_cell(p);
    consumes payload(data);
    produces s: spin(p, data);
    ensures s.c.value == 1;
} by {
    step();
    step(atomic_exchange, { c: a });
    let s = fold(spin(p, data), { c: a });
    step();
    close();
}

void lock(atomic_int* p, uint32* data) diverges {
    shares spin(p, data) as s;
    produces payload(data);
} by {
    step();
    loop diverges {
        shares spin(p, data) as s;
        initialize by close();
        maintain by {
            with(s) {
                let { result: r } = step(atomic_exchange, { c: s.c });
                have r == 0 or r == 1;
            }
        }
    }
    step();
    close();
}

void unlock(atomic_int* p, uint32* data) {
    shares spin(p, data) as s;
    consumes payload(data);
} by {
    step();
    with(s) {
        step(atomic_exchange, { c: s.c });
    }
    step();
    close();
}

void* increment(void* arg) diverges {
    requires arg != 0;
    requires defined(&(arg as (struct counter*))->flag);
    requires defined(&(arg as (struct counter*))->value);
    shares spin(&(arg as (struct counter*))->flag, &(arg as (struct counter*))->value) as s;
    ensures result == 0;
} by {
    step();
    step();
    step(lock, { s: s });
    unfold(payload(&counter->value));
    step();
    // The value protected by this acquisition, before the store.
    have counter->value == (at(statement(2).entry, counter->value) + 1u32 : uint32);
    fold(payload(&counter->value));
    step(unlock, { s: s });
    step();
    close();
}

int32 run_pair(struct counter* counter) diverges {
    requires counter != 0;
    requires defined(&counter->flag);
    requires defined(&counter->value);
    shares spin(&counter->flag, &counter->value) as s;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    let { child: first_child } = step(pthread_create);
    branch {
        true => { step(); close(); }
        false => {}
    }
    let { child: second_child } = step(pthread_create);
    branch {
        true => {
            step(pthread_join, { child: first_child });
            step();
            close();
        }
        false => {}
    }
    step(pthread_join, { child: first_child });
    step(pthread_join, { child: second_child });
    step();
    close();
}

int32 increment_twice(struct counter* counter) diverges {
    requires counter != 0;
    requires defined(&counter->flag);
    requires defined(&counter->value);
    consumes a: atomic_cell(&counter->flag);
    consumes counter->value;
    produces s: spin(&counter->flag, &counter->value);
    ensures s.c.value == 0 or s.c.value == 1;
    ensures result == 0 or result == 1;
} by {
    step();
    have counter->value == 0u32;
    fold(payload(&counter->value));
    let { s: s } = step(init, { a: a });
    step(run_pair, { s: s });
    // The owner can observe the invariant again once the loan ends.
    observe(s);
    step();
    close();
}
