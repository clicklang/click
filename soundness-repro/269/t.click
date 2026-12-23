verifying "t.c";
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p, n - 1); } }
extern void take(int32* p) { consumes p[0..1]; ensures *p == 7; }
extern void give(int32* p) { produces cells(p, 1); }
int32 f() { ensures result == 7; } by { step(); step(); step(); step(); unfold(cells(&y, 1)); step_until(function.exit); close(); }
