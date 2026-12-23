verifying "bng1.c";
void fin(struct b* s) { owns s->d; consumes allocation(s->d, 4); consumes s->d[0..1]; ensures s->d == 0; }
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p + 1, n - 1); } }
void tc(int32* p) { owns cells(p, 1); } by { unfold(cells(p, 1)); step(); fold(cells(p, 1)); step_until(function.exit); close(); }
int32 f(int32* h) { owns cells(h, 1); ensures result == 0 or result == 5; }
