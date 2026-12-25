verifying "t.c";
int32 h(int32* a) { views *a; ensures result == result; }
int32 f(int32* p, int32** pp, int32** qq, int32* z) { requires pp[0] == p; requires qq == pp; requires z == qq[0]; owns uninitialized(p[0..1]); owns pp[0..1]; ensures result == result; }
