verifying "t.c";
int32 f(int32* p) { owns p[0..2]; owns uninitialized(p[2..4]); ensures true; }
