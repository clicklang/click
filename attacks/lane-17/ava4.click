verifying "ava4.c";
resource slot(z: int32**) { owns *z; views **z; }
resource cl(y: int32*) { owns *y; }
int32 f(int32** z, int32* y, int32 n) { owns slot(z); consumes *y; consumes allocation(y, 4);  } by { step(); step(); loop { owns slot(z); owns *y; invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { unfold(slot(z)); step(); fold(slot(z)); step(); close(); } } step_until(function.exit); close(); }
