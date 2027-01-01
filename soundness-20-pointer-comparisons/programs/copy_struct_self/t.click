verifying "t.c";
int32 f(struct v* a, struct v* b) { owns *a; views *b; ensures result == 0 or result == 1; }
