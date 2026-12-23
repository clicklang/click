verifying "a.c";
resource slot(z: int32**) { owns *z; views **z; }
int32 run(int32** z, int32* y) { owns slot(z); consumes *y; consumes allocation(y, 4); } by { step(); step(); loop { owns slot(z); views *y; invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { unfold(slot(z)); step(); fold(slot(z)); step(); close(); } } step(); unfold(slot(z)); step(); fold(slot(z)); close(); }
