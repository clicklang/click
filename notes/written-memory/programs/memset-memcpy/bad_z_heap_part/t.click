verifying "t.c";
extern void sink(uint8* o) { owns o[0..8]; }
void f(uint8* s) { views s[0..8]; }
