int g(int *o, int lo, int hi) { return ((unsigned)hi - (unsigned)lo <= 1073741823u) ? 1 : 2; }
int h(int *o, int n) { return g(o, -n, n); }
