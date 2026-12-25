verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
void f(struct rc* d) { owns *d; }
