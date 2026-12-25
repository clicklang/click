verifying "t.c";
resource buf(q: uint8*) { owns q[0..4]; }
int32 rd(uint8* q) { owns buf(q); ensures result == result; } by { unfold(buf(q)); step(); fold(buf(q)); close(); }
int32 f(uint8* p) { owns uninitialized(p[0..4]); ensures result == result; } by { step(); fold(buf(p)); step(); unfold(buf(p)); step_until(function.exit); close(); }
