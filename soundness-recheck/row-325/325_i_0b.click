verifying "325_i_0b.c";
int32 f(int32* y, int32 i) { requires i == 0; requires y == &gs.b + i; ensures 0 == 1; }
