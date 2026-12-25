verifying "t.c";
resource cell(p: int32*) { owns uninitialized(p[0..1]); }
void f(int32* p) { consumes uninitialized(p[0..1]); produces cell(p); } by { step_until(function.exit); fold(cell(p)); close(); }
int32 g(int32* p) { consumes cell(p); produces uninitialized(p[0..1]); ensures result == result; } by { unfold(cell(p)); step_until(function.exit); close(); }
int32 top() { ensures result == result; }
