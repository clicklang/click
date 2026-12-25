verifying "t.c";
void f(int32* p, int32** pp, int32** qq, int32* z) { requires pp[0] == p; requires qq == pp; requires z == qq[0]; consumes uninitialized(p[0..1]); owns pp[0..1]; produces z[0..1]; }
