verifying "b.c";
resource r(b: struct box*) { owns *b; let q: int32* where address(b->p) == address(q) and b->p == q; }
void set(struct box* b, int32* n) { consumes *b; produces r(b); } by { step(); have address(b->p) == address(n) by close(); have b->p == n by close(); fold(r(b)); step_until(function.exit); close(); }
