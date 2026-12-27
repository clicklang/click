verifying "two_open.c";

resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}

int32 f() {
    owns b(0);
    owns b(0);
    ensures result == 0;
} by {
    let { q: a } = unfold(b(0));
    let { q: c } = unfold(b(0));
    fold(b(0));
    fold(b(0));
    step_until(function.exit);
    close();
}
