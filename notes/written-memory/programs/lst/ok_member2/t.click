verifying "t.c";
resource w(d: int32*) { owns d[0]; owns d[1]; }
resource u(d: int32*) { owns uninitialized(d[0]); owns uninitialized(d[1]); }
extern void h(int32* p) { consumes *p; produces uninitialized(*p); }
void f(int32* d) { consumes w(d); produces u(d); } by { unfold(w(d)); step_until(function.exit); fold(u(d)); close(); }
