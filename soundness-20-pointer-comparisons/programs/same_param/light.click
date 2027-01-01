verifying "t.c";
int32 f(int32* p, int32* q) { ensures result == 0 or result == 1; requires p == q or address(p) != address(q); }
