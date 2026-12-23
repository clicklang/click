int *mk(int n);
void drop(int *p, int n);
int top(int n) { int *a = mk(n); int *b = mk(n); int r = a == b; drop(a, n); drop(b, n); return r; }
