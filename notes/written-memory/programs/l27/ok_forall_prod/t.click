verifying "t.c";
void f(int32* p) { consumes uninitialized(p[0..2]); produces p[0..2]; } by { step_until(function.exit); have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((p as (uint8*))[k]) } by { close(); } close(); }
