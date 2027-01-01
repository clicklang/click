verifying "t.c";
int32 f(int32* p) { views p[0..1]; ensures result == 0 or result == 1; }
