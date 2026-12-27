verifying "mv.cpp";

resource buf(h: struct S*) { owns *h; owns h->d[0..1]; }

extern void swallow(S& h, int32* p) {
    consumes *p;
    owns buf(&h);
    ensures h.d == p;
}

int32 f(S& h, int32* p) {
    owns buf(&h);
    owns *p;
    ensures result == 0;
} by {
    step();
    loop { decreases 1 - i; invariant 0 <= i and i <= 1; }
    step_until(function.exit);
    close();
}
