target "x86_64-unknown-linux-gnu";
verifying "pulse.c";

authorized abstract resource item(p: void*);

resource slot(p: void*) {
    field full: int32;
    owns c: atomic_cell(p);
    owns full of item(p);
    fact full == 0 or full == 1;
    fact c.value == full;
}

int32 exchange_bit(atomic_int* p, int32 v) {
    requires v == 0 or v == 1;
    owns b: slot(p);
    consumes v of item(p);
    produces result of item(p);
    ensures result == 0 or result == 1;
} by {
    let { c: a, full: previous } = unfold(b);
    let { result: r } = step(atomic_exchange, { c: a });
    have r == previous;
    let b = fold(slot(p), { c: a, full: v });
    step();
    close();
}
