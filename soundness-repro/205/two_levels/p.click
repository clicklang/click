verifying "p.c";
resource slot(z: int32**) { owns *z; views **z; }
resource cellm(y: int32*) { owns *y; }
resource w2(y: int32*) { owns cellm(y); }
int32 run(int32** z, int32* y) { owns slot(z); consumes w2(y); consumes allocation(y, 4); } by { step(); step(); loop { owns slot(z); views w2(y); invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { unfold(slot(z)); step(); unfold(w2(y)); unfold(cellm(y)); fold(slot(z)); step(); close(); } } unfold(w2(y)); unfold(cellm(y)); step(); unfold(slot(z)); step(); fold(slot(z)); close(); }
