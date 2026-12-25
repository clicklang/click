verifying "t.cc";
extern void cp(rc* d) { owns *d; }
void f(uint8* o) { owns o[0..8]; requires aligned(o, 4); }
