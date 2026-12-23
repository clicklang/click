verifying "t.c";
int32 set(uint8 *c) { owns *c; ensures result == 0; }
int32 g() { ensures result == 0 or result == 1; }
