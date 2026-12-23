int f(int *p, int *r, int a) { int *q; if (a) { q = p; } else { q = r; } *q = 1; return *p; }
