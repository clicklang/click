verifying "269_no_extern.c";
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p, n - 1); } }
void give(int32* p) { consumes *p; produces cells(p, 1); } by { step(); fold(cells(p, 0)); fold(cells(p, 1)); step_until(function.exit); close(); }
int32 f(int32* y) { consumes *y; ensures result == 7; } by { step(); step(); unfold(cells(y, 1)); step_until(function.exit); close(); }
