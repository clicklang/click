verifying "n3.c";
resource maybe(k: int32, q: int32*) { if (k != 0) { owns *q; } }
int32 f(int32* s, int32* q) { owns *s; owns maybe(0, q); } by { step(); with (maybe(0, q)) { observe(maybe(0, q)); step(); } step_until(function.exit); close(); }
