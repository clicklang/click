int ap(int (*g)(int), int x);
int three(int x) { return 3; }
int inc(int x) { return ap(three, x); }
