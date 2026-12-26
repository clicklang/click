verifying "t.c";
void f(uint8* o, uint64 n) { requires n <= 8; requires o != 0; consumes uninitialized(o[0..8]); produces o[0..8]; }
