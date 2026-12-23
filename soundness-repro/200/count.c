void h(int *o) { *o = *o + 1; } int g(void (*k)(int*), int *o) { k(o); return *o; } int m(int *o) { return g(h, o); }
