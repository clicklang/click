verifying "t.c";
authorized resource slot(pool: int32*) {}
resource W(pool: int32*) { field n: int32; fact count(slot(pool)) == n; }
void issue(int32* pool) { owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); requires count(slot(pool)) == 0; produces slot(pool); ensures 0 == 1; }
by { step_until(function.exit); let w = fold(W(pool), { n: 0 }); create(slot(pool)); unfold(w); have count(slot(pool)) == 0 by { close(); } close(); }
