int h(int *p) { return *p; }
int g(int *d, int *o, int c, int i) { if (o[i] != 0) { return 0; } return h(&d[i]); }
