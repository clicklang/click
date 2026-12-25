verifying "327_global_consumed_read.c";
extern void mess(int32* p) { consumes p[0..4]; }
int32 f() { consumes g[0..4]; ensures 0 == 0; }
