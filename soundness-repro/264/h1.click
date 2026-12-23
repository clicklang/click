target "x86_64-unknown-linux-gnu"; verifying "h1.c";
extern void* take(uint64 n) { requires n == 24u64; allocates(result, n); produces uninitialized((result as (uint8*))[0..24]); ensures result != 0; }
extern void give(void* p) { consumes allocation(p, 24); consumes uninitialized((p as (uint8*))[0..24]); ensures true; }
int32 f() { ensures result == 1; }
