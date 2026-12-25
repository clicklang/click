verifying "t.c";
extern void cn(struct ou* d) { owns *d; }
void f(uint8* o) { owns o[0..12]; requires aligned(o, 4); }
