verifying "t.c";
void f(uint8* o) { consumes uninitialized(o[0..8]); produces o[0..8]; }
