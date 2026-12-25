verifying "345.c";
void f(uint8* p, uint8** o, uint8** oo, uint8* z, int32 m, int32 n) { owns o[0..1]; requires oo == o; requires o[0] == p; requires z == oo[0]; requires 0 <= m and m <= n and n <= 9; consumes p[m..n]; consumes uninitialized(z[0..m]); produces p[0..n]; }
