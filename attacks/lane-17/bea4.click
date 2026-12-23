verifying "bea4.c";
resource slot(z: int32**) { owns *z; views **z; }
resource w(z: int32**) { owns slot(z); }
int32 f(int32** z, int32* y) { owns w(z); consumes *y; consumes allocation(y, 4); } by { unfold(w(z)); unfold(slot(z)); step(); fold(slot(z)); fold(w(z)); step(); unfold(w(z)); unfold(slot(z)); step(); fold(slot(z)); fold(w(z)); close(); }
