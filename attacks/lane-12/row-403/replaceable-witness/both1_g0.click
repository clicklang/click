verifying "b.c";
resource r(b: struct box*) { owns *b; let q: int32* where b->p == q and address(b->p) == address(q); }
void set(struct box* b, int32* n) { owns r(b); } by { unfold(r(b)); step(); have address(b->p) == address(n) by close(); have b->p == n by close(); fold(r(b)); step_until(function.exit); close(); }
int32 g(struct box* b, int32* n) { owns r(b); ensures result == 0 or result == 1; }
