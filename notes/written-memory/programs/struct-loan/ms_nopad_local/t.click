verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
int32 f() { ensures result == 0; }
