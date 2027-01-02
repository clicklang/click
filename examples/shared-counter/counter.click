target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "counter.c";

// Only the caller holds the authority to issue and retire these units.
authorized resource ticket(p: void*) {}

authorized resource credit(p: uint32*) {}
resource payload(p: uint32*) {
    owns *p;
    owns authority(credit(p));
    fact (*p == 0u32 and count(credit(p)) == 2) or
         (*p == 1u32 and count(credit(p)) == 1) or
         (*p == 2u32 and count(credit(p)) == 0);
}
resource spin(p: void*, data: uint32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    fact 0 <= c.value;
    fact c.value <= 1;
    // Free holds the integer. Locked holds the winner's ticket.
    owns (c.value) of payload(data);
    owns (1 - c.value) of ticket(p);
}

void init(atomic_int* p, uint32* data) {
    owns a: atomic_cell(p);
    ensures a.value == 1;
} by {
    step();
    step(atomic_exchange, { c: a });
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
        have s.c.value == 0 by { close(); }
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
    consumes credit(&(arg as (struct counter*))->value);
    ensures result == 0;
} by {
    step();
    step();
    step(lock, { s: s });
    unfold(payload(&counter->value));
    observe(credit(&counter->value));
    have 1 <= count(credit(&counter->value));
    if counter->value == 0u32 {
        have count(credit(&counter->value)) == 2;
        destroy(credit(&counter->value));
        have count(credit(&counter->value)) == 1;
        step();
        have counter->value == (at(statement(2).entry, counter->value) + 1u32 : uint32);
        have counter->value == 1u32;
        fold(payload(&counter->value));
        step(unlock, { s: s });
        step();
        close();
    } else {
        have counter->value == 1u32 by {
            cases {
                counter->value == 0u32 and count(credit(&counter->value)) == 2 => { close(); }
                counter->value == 1u32 and count(credit(&counter->value)) == 1 => { close(); }
                counter->value == 2u32 and count(credit(&counter->value)) == 0 => {
                    have count(credit(&counter->value)) == 0;
                    have 1 <= count(credit(&counter->value));
                    have 1 <= 0;
                    close();
                }
            }
        }
        have count(credit(&counter->value)) == 1;
        destroy(credit(&counter->value));
        have count(credit(&counter->value)) == 0;
        step();
        have counter->value == (at(statement(2).entry, counter->value) + 1u32 : uint32);
        have counter->value == 2u32;
        fold(payload(&counter->value));
        step(unlock, { s: s });
        step();
        close();
    }
}

int32 run_pair(struct counter* counter) diverges {
    requires counter != 0;
    requires defined(&counter->flag);
    requires defined(&counter->value);
    owns a: atomic_cell(&counter->flag);
    owns counter->value;
    owns authority(ticket(&counter->flag));
    owns authority(credit(&counter->value));
    requires count(ticket(&counter->flag)) == 0;
    requires count(credit(&counter->value)) == 0;
    requires a.value == 1;
    requires counter->value == 0u32;
    ensures count(ticket(&counter->flag)) == 0;
    ensures count(credit(&counter->value)) == 0;
    ensures a.value == 1;
    ensures result == 0 or result == 1;
    ensures result == 0 or counter->value == 2u32;
    ensures result == 1 or counter->value == 0u32 or counter->value == 1u32;
} by {
    create(2 of credit(&counter->value));
    fold(payload(&counter->value));
    let s = fold(spin(&counter->flag, &counter->value), { c: a });
    create(2 of ticket(&counter->flag));
    step();
    step();
    let { child: first_child } = step(pthread_create);
    branch {
        true => {
            destroy(2 of ticket(&counter->flag));
            have count(ticket(&counter->flag)) == 0;
            let { c: a } = unfold(s);
            have a.value == 1 by {
                cases {
                    a.value == 0 => {
                        observe(1 of ticket(&counter->flag));
                        have 1 <= count(ticket(&counter->flag));
                        have count(ticket(&counter->flag)) == 0;
                        have 1 <= 0;
                        close();
                    }
                    a.value == 1 => { close(); }
                }
            }
            unfold(payload(&counter->value));
            have count(credit(&counter->value)) == 2;
            have counter->value == 0u32;
            destroy(2 of credit(&counter->value));
            step();
            close();
        }
        false => {}
    }
    let { child: second_child } = step(pthread_create);
    branch {
        true => {
            step(pthread_join, { child: first_child });
            destroy(2 of ticket(&counter->flag));
            have count(ticket(&counter->flag)) == 0;
            let { c: a } = unfold(s);
            have a.value == 1 by {
                cases {
                    a.value == 0 => {
                        observe(1 of ticket(&counter->flag));
                        have 1 <= count(ticket(&counter->flag));
                        have count(ticket(&counter->flag)) == 0;
                        have 1 <= 0;
                        close();
                    }
                    a.value == 1 => { close(); }
                }
            }
            unfold(payload(&counter->value));
            have count(credit(&counter->value)) == 1;
            have counter->value == 1u32;
            destroy(1 of credit(&counter->value));
            step();
            close();
        }
        false => {}
    }
    step(pthread_join, { child: first_child });
    step(pthread_join, { child: second_child });
    destroy(2 of ticket(&counter->flag));
    have count(ticket(&counter->flag)) == 0;
    let { c: a } = unfold(s);
    have a.value == 1 by {
        cases {
            a.value == 0 => {
                observe(1 of ticket(&counter->flag));
                have 1 <= count(ticket(&counter->flag));
                have count(ticket(&counter->flag)) == 0;
                have 1 <= 0;
                close();
            }
            a.value == 1 => { close(); }
        }
    }
    unfold(payload(&counter->value));
    have count(credit(&counter->value)) == 0;
    have counter->value == 2u32;
    step();
    close();
}

int32 increment_twice(struct counter* counter) diverges {
    requires counter != 0;
    requires defined(&counter->flag);
    requires defined(&counter->value);
    owns a: atomic_cell(&counter->flag);
    owns counter->value;
    owns authority(ticket(&counter->flag));
    owns authority(credit(&counter->value));
    requires count(ticket(&counter->flag)) == 0;
    requires count(credit(&counter->value)) == 0;
    ensures count(ticket(&counter->flag)) == 0;
    ensures count(credit(&counter->value)) == 0;
    ensures a.value == 1;
    ensures result == 0 or result == 1;
    ensures result == 0 or counter->value == 2u32;
    ensures result == 1 or counter->value == 0u32 or counter->value == 1u32;
} by {
    step();
    have counter->value == 0u32;
    step(init, { a: a });
    step(run_pair, { a: a });
    step();
    close();
}
