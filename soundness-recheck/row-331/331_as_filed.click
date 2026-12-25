verifying "331_as_filed.c";
void f(uint8* p, uint8** o, uint8** oo, uint8* q, int32 n) { views o[0..1]; requires 1 <= n and n <= 9; requires oo == o; requires o[0] == p; requires q == oo[0]; consumes uninitialized(p[0..n]); produces q[0..n]; }
