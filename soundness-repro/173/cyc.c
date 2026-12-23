int f(int x) { return x; }
int use(int (*g)(int), int x) { return g(x); }
int top(int x) { return use(f, x); }
