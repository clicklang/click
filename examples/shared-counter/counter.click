target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "counter.c";

// Only the caller holds the authority to issue and retire these units.
authorized resource ticket(p: void*) {}

resource payload(data: uint32*) {
    owns *data;
}

resource spin(p: void*, data: uint32*) {
    owns c: atomic_cell(p);
    fact 0 <= c.value;
    fact c.value <= 1;
    // Free holds the integer. Locked holds the winner's ticket.
    owns (c.value) of payload(data);
    owns (1 - c.value) of ticket(p);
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
    consumes ticket(p);
    produces payload(data);
} by {
    step();
    loop diverges {
        shares spin(p, data) as s;
        owns ticket(p);
        initialize by close();
        maintain by {
            with(s) {
                step(atomic_exchange, { c: s.c });
            }
        }
    }
    step();
    close();
}

void unlock(atomic_int* p, uint32* data) {
    shares spin(p, data) as s;
    consumes payload(data);
    produces ticket(p);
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
    owns ticket(&(arg as (struct counter*))->flag);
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
    owns 2 of ticket(&counter->flag);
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
    owns authority(ticket(&counter->flag));
    requires count(ticket(&counter->flag)) == 0;
    produces s: spin(&counter->flag, &counter->value);
    ensures count(ticket(&counter->flag)) == 0;
    ensures s.c.value == 1;
    ensures result == 0 or result == 1;
} by {
    step();
    have counter->value == 0u32;
    fold(payload(&counter->value));
    let { s: s } = step(init, { a: a });
    create(2 of ticket(&counter->flag));
    step(run_pair, { s: s });
    // Both tickets are back, including any that were never lent.
    destroy(2 of ticket(&counter->flag));
    have count(ticket(&counter->flag)) == 0;
    let { c: cell } = unfold(s);
    have cell.value == 1 by {
        if cell.value == 0 {
            // This would put a live member in an empty population.
            observe(1 of ticket(&counter->flag));
            close();
        } else { close(); }
    }
    let s = fold(spin(&counter->flag, &counter->value), { c: cell });
    step();
    close();
}
