verifying "t.c";
resource wp(p: int32*) { owns p[0..2]; }
void f(int32* p, int32* s) { consumes uninitialized(p[0..2]); views s[0..2]; produces wp(p); } by { step_until(function.exit); have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((p as (uint8*))[k]) } by { close(); } fold(wp(p)); close(); }
