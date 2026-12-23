verifying "t.c";
authorized resource slot(pool: int32*) {}
resource W(pool: int32*) { field n: int32; owns authority(slot(pool)); fact count(slot(pool)) == n; }
void issue(int32* pool) { owns authority(slot(pool)); requires count(slot(pool)) == 0; ensures count(slot(pool)) == 0; }
by { step_until(function.exit); let w = fold(W(pool), { n: 0 }); unfold(w); close(); }
