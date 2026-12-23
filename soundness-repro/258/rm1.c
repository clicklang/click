void f(int *d, int *w) { w[1] = 0; w[1] = 1; d[1] = 7; }
int g(int *d, int *w) { d[1] = 5; f(d, w); return d[1]; }
