verifying "319_extern_allocator_reuse.c";
extern int32* get() { produces uninitialized(result[0..1]); }
extern void put(int32* p) { consumes p[0..1]; }
int32 f() { ensures 0 == 0; }
