verifying "p.c";
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p + 1, n - 1); } }
void via(int32** o, int32 v) { views *o; owns **o; ensures **o == v; }
void tc(int32* p) { owns cells(p, 1); } by { unfold(cells(p, 1)); step(); fold(cells(p, 1)); step_until(function.exit); close(); }
int32 f() { ensures result == 2; } by { step_until(statement(3).entry); fold(cells(&x + 1, 0)); fold(cells(&x, 1)); step(); step_until(function.exit); close(); }
