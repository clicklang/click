verifying "t.c";
resource buf(q: uint8*) { owns q[0..4]; }
int32 rd(uint8* q) { owns buf(q); ensures result == result; } by { unfold(buf(q)); step(); fold(buf(q)); close(); }
int32 f(uint8* p, uint8* z) { owns uninitialized(p[0..4]); requires z == p; ensures result == result; } by { step(); fold(buf(z)); step(); unfold(buf(z)); step_until(function.exit); close(); }
