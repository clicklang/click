verifying "t.c";
resource ws(s: struct s*) { owns *s; }
void f(struct s* s) { consumes uninitialized(*s); produces ws(s); } by { step_until(function.exit); have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((s as (uint8*))[k]) } by { close(); } fold(ws(s)); close(); }
