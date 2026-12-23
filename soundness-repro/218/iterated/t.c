void f(int *d, int *o) { o[-2] = 0; o[-1] = 0; o[-2] = 1; d[-2] = 7; }
int g(int *d, int *o) { d[-2] = 5; f(d, o); return d[-2]; }
