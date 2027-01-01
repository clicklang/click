target "x86_64-unknown-linux-gnu";
verifying "guard.c";

resource payload(data: int32*) {
    owns *data;
}

resource spin(p: void*, data: int32*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
    owns (c.value) of payload(data);
}

void init(atomic_int* p, int32* data) {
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

void lock(atomic_int* p, int32* data) diverges {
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

void unlock(atomic_int* p, int32* data) {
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

void set(atomic_int* p, int32* data) diverges {
    shares spin(p, data) as s;
} by {
    step(lock, { s: s });
    unfold(payload(data));
    step();
    have *data == 42;
    fold(payload(data));
    step(unlock, { s: s });
    step();
    close();
}

void run(atomic_int* p, int32* data) diverges {
    consumes a: atomic_cell(p);
    consumes *data;
    produces s: spin(p, data);
} by {
    fold(payload(data));
    let { s: s } = step(init, { a: a });
    step(set, { s: s });
    step();
    close();
}
