verifying "t.c";
resource buf(q: uint8*) { owns q[0..4]; }
resource mid(q: uint8*) { owns q[1..2]; }
int32 f(uint8* p, uint8* z) { owns uninitialized(p[0..4]); requires p == z + 1; ensures result == result; } by { fold(mid(z)); unfold(mid(z)); step(); close(); }
