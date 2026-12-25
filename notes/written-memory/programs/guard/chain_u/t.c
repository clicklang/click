void f(int *p) { }
int g(int *p) { return *p; }
int top(void) { int x; f(&x); return g(&x); }
