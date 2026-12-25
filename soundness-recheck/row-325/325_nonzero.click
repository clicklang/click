verifying "325_nonzero.c";
int32 f(int32* y, int32 i) { requires y != &gs.b + 1; ensures 0 == 1; }
