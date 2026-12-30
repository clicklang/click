target "x86_64-unknown-linux-gnu";
verifying "spin.c";

abstract resource permit(p: void*);

resource spin(p: void*) {
    owns c: atomic_cell(p);
    owns (c.value) of permit(p);
    fact c.value == 0 or c.value == 1;
}

void spin_init(atomic_int* p) {
    consumes c: atomic_cell(p);
    consumes permit(p);
    produces s: spin(p);
    ensures s.c.value == 1;
} by {
    step(atomic_exchange, { c: c });
    let s = fold(spin(p), { c: c });
    step();
    close();
}

int32 try_lock(atomic_int* p) {
    shares spin(p) as s;
    produces result of permit(p);
    ensures result >= 0;
    ensures result == 0 or result == 1;
} by {
    with(s) {
        let { result: r } = step(atomic_exchange, { c: s.c });
        have r == 0 or r == 1;
    }
    step();
    close();
}

void lock(atomic_int* p) diverges {
    shares spin(p) as s;
    produces permit(p);
} by {
    loop diverges {
        shares spin(p) as s;
        initialize by close();
        maintain by {
            step(try_lock, { s: s });
        }
    }
    step();
    close();
}

void unlock(atomic_int* p) {
    shares spin(p) as s;
    consumes permit(p);
} by {
    with(s) {
        step(atomic_exchange, { c: s.c });
    }
    step();
    close();
}

int32 try_round_trip(atomic_int* p) {
    shares spin(p) as s;
    ensures result == 0 or result == 1;
} by {
    let { result: acquired } = step(try_lock, { s: s });
    if acquired == 0 {
        step();
        step();
        close();
    } else {
        have acquired == 1 by close();
        step();
        step();
        step(unlock, { s: s });
        step();
        close();
    }
}
