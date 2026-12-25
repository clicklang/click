verifying "327_uninit_back.c";
extern void mess(int32* p) { consumes p[0..4]; produces uninitialized(p[0..4]); }
int32 f() { consumes g[0..4]; produces uninitialized(g[0..4]); ensures 0 == 0; }
