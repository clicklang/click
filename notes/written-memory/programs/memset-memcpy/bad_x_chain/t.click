verifying "t.c";
void f(uint8* o, struct rc *s, uint8* m) { consumes uninitialized(o[0..8]); owns uninitialized(m[0..8]); owns *s; produces o[0..8]; }
