verifying "t.c";
resource wp(p: int32*) { owns p[0..2]; }
void f(int32* p) { consumes uninitialized(p[0..2]); produces wp(p); } by { step_until(function.exit); fold(wp(p)); close(); }
