verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
void f(uint8* o) { owns o[0..8]; requires aligned(o, 4); }
