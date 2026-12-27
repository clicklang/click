verifying "beside_wrapper.c";

resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}

resource bb(k: int32) { owns b(k); }

extern void one_bb() { owns bb(0); }

int32 f() {
    owns bb(0);
    owns b(0);
    ensures result == 0;
} by {
    let { q: before } = unfold(b(0));
    fold(b(0));
    step();
    let { q: after } = unfold(b(0));
    have after == before by close();
    fold(b(0));
    step_until(function.exit);
    close();
}
