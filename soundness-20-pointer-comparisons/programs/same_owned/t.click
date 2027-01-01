verifying "t.c";
int32 f(int32* p, int32* q) { owns *p; owns *q; ensures result == 0 or result == 1; }
