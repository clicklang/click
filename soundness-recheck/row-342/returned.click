verifying "returned.c";
void f(uint8* p, uint8* z, int32 n) { requires 0 <= n and n < 4; requires p + n == z + n; consumes uninitialized(p[0..4]); produces z[0..4]; }
