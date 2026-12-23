verifying "a.c";
resource slot(z: int32**) { owns *z; views **z; }
int32 run(int32** z, int32* y) { owns slot(z); consumes *y; consumes allocation(y, 4); } by { with(slot(z)) { step(); } step(); unfold(slot(z)); step(); fold(slot(z)); close(); }
