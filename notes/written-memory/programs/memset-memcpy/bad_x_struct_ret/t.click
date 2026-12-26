verifying "t.c";
void f(uint8* o, struct rc* s) { consumes uninitialized(o[0..8]); owns *s; produces o[0..8]; }
