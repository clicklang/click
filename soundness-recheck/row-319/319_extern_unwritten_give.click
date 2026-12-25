verifying "319_extern_unwritten_give.c";
abstract resource k();
extern void take(int32* p) { consumes p[0..1]; produces k(); }
extern void give(int32* p) { consumes k(); produces uninitialized(p[0..1]); }
int32 f() { ensures 0 == 0; }
