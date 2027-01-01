verifying "t.c";
int32* f(int32* b, int32 i) { views b[0..8]; requires 0 <= i and i < 8; ensures 0 == 0; }
