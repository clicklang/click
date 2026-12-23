verifying "t.c";
int32 f(int32* a, int32* b) { requires a == b; owns *a; ensures result == 2; }
int32 g() { ensures result == 2; }
int32 h(int32* p) { ensures p == 0 implies result == 1; }
int32 k() { ensures result == 1; }
