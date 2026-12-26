verifying "t.c";
void f(int32* o, uint8* s) { consumes uninitialized(o[0..1]); views s[0..4]; produces o[0..1]; }
