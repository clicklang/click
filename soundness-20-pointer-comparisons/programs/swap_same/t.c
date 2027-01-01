void f(int *a, int *b) { int t; if (a == b) return; t = *a; *a = *b; *b = t; }
