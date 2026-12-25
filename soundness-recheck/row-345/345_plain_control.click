verifying "345_plain_control.c";
void f(uint8* p, uint8* z, int32 m, int32 n) { requires z == p; requires 0 <= m and m <= n and n <= 9; consumes p[m..n]; consumes uninitialized(z[0..m]); produces p[0..n]; }
