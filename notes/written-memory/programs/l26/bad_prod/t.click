verifying "t.c";
resource box(p: int32*) { owns p[0..4]; }
void g(int32* x) { consumes uninitialized(x[0..4]); produces box(x); } by { step_until(function.exit); fold(box(x)); close(); }
