verifying "t.c";
void f(uint8* o, uint8* s) { consumes uninitialized(o[0..8]); views s[0..8]; produces o[0..8]; }
