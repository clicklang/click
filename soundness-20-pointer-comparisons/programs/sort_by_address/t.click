verifying "t.c";
int32 f(struct m* a, struct m* b) { owns *a; owns *b; ensures result == 0 or result == 1; }
