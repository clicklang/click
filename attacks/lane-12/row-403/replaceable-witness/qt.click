verifying "q.c";
resource r(b: struct box*) { owns *b; let q: int32* where b->p == q; }
void set(struct box* b, int32* n) { owns r(b); } by { unfold(r(b)); step(); have address(b->p) == address(n) by close(); fold(r(b)); step_until(function.exit); close(); }
