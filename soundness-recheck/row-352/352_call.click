verifying "352_call.c";
extern void un(uint8* p) { consumes p[0..2]; produces uninitialized(p[0..2]); }
void f(uint8* a, uint8** o, int32 i) { views o[0..1]; requires 0 <= i and i < 2; requires a + i == o[0] + i; owns a[0..2]; }
