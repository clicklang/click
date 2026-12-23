int ap(int (*g)(int), int x);
int inc(int x) { return ap(inc, x); }
