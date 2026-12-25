verifying "325_i_0.c";
int32 f(int32* y, int32 i) { requires y + i == &gs.b + i; ensures 0 == 1; }
