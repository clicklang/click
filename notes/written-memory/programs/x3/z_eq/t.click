verifying "t.c";
resource buf(q: uint8*) { owns q[0..4]; }
resource mid(q: uint8*) { owns q[1..2]; }
int32 f(uint8* p, uint8* z) { owns uninitialized(p[0..4]); requires z == p; ensures result == result; } by { fold(buf(z)); unfold(buf(z)); step(); close(); }
