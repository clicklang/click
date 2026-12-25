verifying "352_control_a_o_0.c";
extern void un(uint8* p) { consumes p[0..2]; produces uninitialized(p[0..2]); }
void f(uint8* a, uint8** o, int32 i) { views o[0..1]; requires a == o[0]; owns a[0..2]; }
