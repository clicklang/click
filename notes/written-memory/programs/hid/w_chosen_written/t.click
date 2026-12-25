verifying "t.c";
resource bw(w: uint64*) { owns *w; let q: int32* where w[0] == address(q); owns *q; }
void f(uint64* w, int32* x, int32* y) { consumes *w; consumes uninitialized(*x); owns uninitialized(*y); produces bw(w); } by { step(); step();  have w[0] == address(x); fold(bw(w)); step_until(function.exit); close(); }
