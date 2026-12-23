verifying "a.c";
extern int32* same(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures result[0] == old(p[0]); }
int32 f() { ensures result == 1; }
