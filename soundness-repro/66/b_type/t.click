verifying "t.c";
int32 f(uint32 x) { requires x == 0u32; ensures result == 1; }
