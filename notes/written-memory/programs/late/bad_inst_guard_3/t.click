verifying "t.c";
resource fi(p: int32*) { field s: int32; if p != 0 { owns uninitialized(*p); } }
int32 g(int32* q) { consumes x: fi(q); ensures result == result; } by { if q == 0 { step_until(function.exit); close(); } else { unfold(x); step_until(function.exit); close(); } }
