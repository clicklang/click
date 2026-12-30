target "x86_64-unknown-linux-gnu";
verifying "pulse.c";

resource bit(p: void*) {
    owns c: atomic_cell(p);
    fact c.value == 0 or c.value == 1;
}

int32 exchange_bit(atomic_int* p, int32 v) {
    owns b: bit(p);
    requires v == 0 or v == 1;
    ensures result == 0 or result == 1;
    ensures result == old(b.c.value);
    ensures b.c.value == v;
} by {
    let { c: a } = unfold(b);
    let { result: r } = step(atomic_exchange, { c: a });
    have r == 0 or r == 1;
    let b = fold(bit(p), { c: a });
    step();
    close();
}

int32 pulse(atomic_int* p) {
    owns b: bit(p);
    ensures result == 1;
    ensures b.c.value == 0;
}

int32 direct_pulse(atomic_int* p) {
    owns b: bit(p);
    ensures result == 1;
    ensures b.c.value == 0;
} by {
    let { c: a } = unfold(b);
    step(atomic_exchange, { c: a });
    step(atomic_exchange, { c: a });
    let b = fold(bit(p), { c: a });
    step();
    close();
}

int32 interrupted(atomic_int* p) {
    owns b: bit(p);
    ensures result == 0;
    ensures b.c.value == 0;
}
