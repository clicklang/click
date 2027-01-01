verifying "t.c";
int32 f(uint8* d, uint8 const* s) { owns d[0..8]; views s[0..8]; ensures result == 0 or result == 1; }
