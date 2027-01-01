verifying "t.c";
int32 f(struct b* b) { owns *b; ensures result == 0 or result == 1; }
