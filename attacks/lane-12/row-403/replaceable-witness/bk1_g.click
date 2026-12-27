verifying "bk.c";
resource bb(b: struct box*) { owns *b; let q: int32* where b->p == q and address(b->p) == address(q); owns q[0..1]; owns allocation(q, 4); }
void renew(struct box* b) { owns bb(b); } by { unfold(bb(b)); step(); step(); if n == 0 { step_until(function.exit); fold(bb(b)); close(); } else { step(); step(); step(); step(); step(); step();  have b->p == n by close(); have address(b->p) == address(n) by close(); fold(bb(b)); step_until(function.exit); close(); } }
int32 g(struct box* b, int32* q) { owns bb(b); ensures result == 0 or result == 1; }
int32 h(struct box* b) { owns bb(b); }
