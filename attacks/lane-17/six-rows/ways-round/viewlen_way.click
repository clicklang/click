verifying "more.c";
resource vf(n: int32*, d: int32*) { field k: int32; views *n; owns d[0..*n]; }
extern void nop() { ensures 0 == 0; }
void viewlen(int32* n, int32* d, int32* z, int32* q) { owns v: vf(n, d); owns *q; requires separate(v, memory(*z)); ensures separate(at(function.entry, v), memory(*z)); } by { step_until(function.exit); close(); }
