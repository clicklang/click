verifying "a.c";
resource slot(z: int32**) { owns *z; views **z; }
int32 run(int32** z, int32* y) { owns *z; consumes *y; consumes allocation(y, 4); } by { step(); fold(slot(z)); step(); unfold(slot(z)); step(); close(); }
