verifying "t.c";
int32 f(int32* p, int32* end) { ensures result == 0 or result == 1; requires p == end or address(p) != address(end); }
