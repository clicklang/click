struct s { int len; int k; };
void f(int *d, int *slot) { struct s x; x.len = 1; x.len = 2; }
