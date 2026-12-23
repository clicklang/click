verifying "avc2.c";
resource slot(z: int32**) { owns *z; views **z; }
resource cl(y: int32*) { owns *y; }
int32 f(int32** z, int32* y) { owns slot(z); consumes *y; consumes allocation(y, 4); } by { unfold(slot(z)); step(); fold(slot(z)); step(); unfold(slot(z)); step(); fold(slot(z)); close(); }
