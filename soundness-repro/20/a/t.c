int get(int *p) { return p[0]; }
int use(int (*f)(int *)) { int x; return f(&x); }
int top(void) { return use(&get); }
