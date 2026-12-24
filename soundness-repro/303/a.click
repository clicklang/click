resource buf(q: uint8*) { owns q[0..4]; }
verifying "a.c";
int32 f(uint8* p, uint8* z, int32 i) {
    owns uninitialized(p[0..4]);
    requires z == p;
    ensures result == 1;
} by { fold(buf(z)); unfold(buf(z)); }
int32 main() { ensures result == 1; }
