verifying "w.c";
resource r(b: struct box*) { owns *b; let q: int32* where b->w == address(q); }
void set(struct box* b, int32* n) { consumes *b; produces r(b); } by { step(); have b->w == address(n) by close(); fold(r(b)); step_until(function.exit); close(); }
