verifying "t.c";
int32 f(int32* p, int32* end) { views p[0..1]; views end[0..1]; ensures result == 0 or result == 1; }
