resource one(q: uint8*) { owns uninitialized(q[1..2]); }
verifying "t.c";
int32 f(uint8* p, uint8* z) {
    owns uninitialized(p[0..1]);
    requires p == z + 1;
    ensures result == result;
} by {
    fold(one(z));
    unfold(one(z));
}
