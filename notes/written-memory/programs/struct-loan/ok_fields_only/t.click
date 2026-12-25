verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
int32 f(struct rc* d) { owns *d; ensures result == result; }
