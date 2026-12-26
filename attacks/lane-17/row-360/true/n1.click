verifying "n1.c";
resource small(k: int32) { fact k < 5; }
int32 f(int32* s, int32* q) { owns *s; owns small(3); } by { step(); with (small(3)) { observe(small(3)); step(); } step_until(function.exit); close(); }
