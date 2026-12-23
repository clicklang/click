verifying "a.c";
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p + 1, n - 1); } }
void touch(int32* p) { owns cells(p, 1); } by { unfold(cells(p, 1)); step(); fold(cells(p, 1)); step_until(function.exit); close(); }
int32 f() { ensures result == 1; } by { step(); step(); fold(cells(&y + 1, 0)); fold(cells(&y, 1)); step(); unfold(cells(&y, 1)); step_until(function.exit); close(); }
