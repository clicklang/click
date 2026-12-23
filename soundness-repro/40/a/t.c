void clear(int32* occ) { occ[0] = 0; }
void f(int32* data, int32* occ) { clear(occ); data[0] = 7; }
int32 g(int32* data, int32* occ) { data[0] = 1; f(data, occ); return data[0]; }
