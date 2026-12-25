verifying "319_pointer_param.c";
extern void take(int32* p) { consumes p[0..1]; }
extern void give(int32* p) { produces uninitialized(p[0..1]); }
int32 f(int32* y) { consumes y[0..1]; ensures 0 == 0; }
