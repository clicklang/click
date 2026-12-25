verifying "t.c";
resource bw(w: uint64*) { owns *w; let q: int32* where w[0] == address(q); owns *q; }
void f(uint64* w, int32* x) { requires aligned(x, 4); consumes *w; consumes uninitialized(*x); produces bw(w); } by { step();  have w[0] == address(x); fold(bw(w)); step_until(function.exit); close(); }
