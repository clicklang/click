void f(int32* data, int32* occ) { int32 t; t = 7; data[0] = t; }
int32 g(int32* occ, int32* d) { d[0] = 1; f(d, occ); return d[0]; }
