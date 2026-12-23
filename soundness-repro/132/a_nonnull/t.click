verifying "t.c";
int32 f(int32* p) { ensures p == 0 implies result == 1; }
int32 g() { ensures result == 1; }
