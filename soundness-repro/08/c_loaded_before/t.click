verifying "t.c";
int32 f(struct box* s) { owns *s; ensures result == 0; }
