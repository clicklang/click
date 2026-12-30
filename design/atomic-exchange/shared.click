target "x86_64-unknown-linux-gnu";
verifying "pulse.c";

resource bit(p: void*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
}

int32 exchange_bit(atomic_int* p, int32 v) {
    shares bit(p) as b;
    requires v == 0 or v == 1;
    ensures result == 0 or result == 1;
} by {
    with(b) {
        let { result: r } = step(atomic_exchange, { c: b.c });
        have r == 0 or r == 1;
    }
    step();
    close();
}

int32 pulse(atomic_int* p) {
    shares bit(p) as b;
    ensures result == 0 or result == 1;
} by {
    step(exchange_bit, { b: b });
    step(exchange_bit, { b: b });
    step();
    close();
}

int32 direct_pulse(atomic_int* p) {
    shares bit(p) as b;
    ensures result == 0 or result == 1;
} by {
    with(b) {
        step(atomic_exchange, { c: b.c });
    }
    with(b) {
        let { result: r } = step(atomic_exchange, { c: b.c });
        have r == 0 or r == 1;
    }
    step();
    close();
}

int32 interrupted(atomic_int* p) {
    owns b: bit(p);
    ensures b.c.value == 0 or b.c.value == 1;
    ensures result == 0 or result == 1;
} by {
    step(exchange_bit, { b: b });
    step(pulse, { b: b });
    step(exchange_bit, { b: b });
    with(b) {}
    step();
    close();
}
