verifying "keep_loop2.c";

resource R(x: struct s*) {
    owns *x;
    let q: int32* where x->d == q;
}

extern void op(int32* p) { owns *p; }

int32 lp(struct s* h, int32* p, int32 n) {
    requires aligned(h, 8);
    owns R(h);
    owns *p;
    ensures result == 0;
} by {
    let { q: before } = unfold(R(h));
    step_until(loop(0).entry);
    loop {
        owns *p;
        owns *h;
        invariant h->d == before;
        invariant 0 <= i;
        decreases n - i;
    }
    fold(R(h));
    step_until(function.exit);
    close();
}
