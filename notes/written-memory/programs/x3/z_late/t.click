verifying "t.c";
resource buf(q: uint8*) { owns q[0..4]; }
int32 f(uint8* p, uint8* z) { owns uninitialized(p[0..4]); ensures result == result; } by { fold(buf(p)); branch { true => { unfold(buf(z)); step(); close(); } false => { step(); close(); } } }
