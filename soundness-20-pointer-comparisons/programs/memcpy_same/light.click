verifying "t.c";
int32 f(uint8* d, uint8 const* s, int32 n) { owns d[0..n]; views s[0..n]; requires 0 <= n; ensures result == 0 or result == 1; requires d == s or address(d) != address(s); }
