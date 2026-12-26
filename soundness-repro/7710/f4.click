verifying "t.c";
resource c(w: uint64) { let q: int32* where w == address(q); owns allocation(q, 4); owns q[0..1]; } extern void ew(uint64 w) { consumes c(w); }
int32 f4(int32* x, uint64 w) { requires w == address(x); consumes c(w); ensures 0 == 0; }
