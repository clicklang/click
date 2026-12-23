int ap(int (*g)(int), int x) { return g(x); }
int inc(int x) { return ap(inc, x); }
