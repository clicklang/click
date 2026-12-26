verifying "t.c";
void f(uint8* o, uint8* s, uint8* m) { consumes uninitialized(o[0..8]); owns uninitialized(m[0..8]); owns s[0..8]; produces o[0..8]; }
