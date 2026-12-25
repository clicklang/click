resource buf(q: uint8*) { owns uninitialized(q[0..4]); }
verifying "t.c";
extern uint8* id(uint8* q) {
    ensures result == q;
}
int32 f() {
    ensures result == result;
} by {
    step();
    step();
    step();
    step();
    fold(buf(q));
    unfold(buf(q));
}
