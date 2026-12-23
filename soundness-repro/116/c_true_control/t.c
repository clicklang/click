int G[4];
void clear(void) { G[0] = 0; }
void f(int* data, int* occ) { clear(); }
int g(int* data) { data[0] = 1; f(data, G); return data[0]; }
