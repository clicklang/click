verifying "wrong.c";

resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }

extern void attach(struct s* h, int32* p) {
    consumes *p;
    owns buf(h);
    ensures h->d == p;
}

extern void set7(struct s* h) {
    owns buf(h);
    ensures h->d == old(h->d);
    ensures h->d[0] == 7;
}

int32 f(struct s* h, int32* p) {
    requires aligned(h, 8);
    owns buf(h);
    owns *p;
    ensures result == 5;
} by {
    step(); step(); step(); step();
    loop { decreases 1 - i; invariant i <= 1; }
    step();
    step(set7);
    step();
    step_until(function.exit);
    close();
}
