verifying "t.c";
int32 f(int32* q) { owns *q; ensures result == 0 or result == 1; }
