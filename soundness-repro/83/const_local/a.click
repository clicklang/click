verifying "a.c";
resource slot(z: int32**) { owns *z; views **z; }
void put(int32** z) { owns slot(z); } by { step(); unfold(slot(z)); step(); fold(slot(z)); step_until(function.exit); close(); }
