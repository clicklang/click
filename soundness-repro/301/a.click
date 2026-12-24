verifying "a.c";
extern void g(uint8* p) { consumes p[0..4]; produces uninitialized(p[0..4]); }
int32 f(uint8* p) { consumes p[0..4]; ensures result == result; }
