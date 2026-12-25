verifying "269_closed_7_ens_old.c";
resource hold(p: int32*) { owns *p; }
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p, n - 1); } }
void take(int32* p) { consumes *p; produces hold(p); ensures *p == old(*p); } by { fold(hold(p)); step_until(function.exit); close(); }
void give(int32* p) { consumes hold(p); produces cells(p, 1); } by { unfold(hold(p)); step(); fold(cells(p, 0)); fold(cells(p, 1)); step_until(function.exit); close(); }
int32 f() { ensures result == 7; } by { step(); step(); step(); step(); unfold(cells(&y, 1)); step_until(function.exit); close(); }
