int f(int *p, int e) { int r; if (e != 0) { r = 1; } else { r = 0; } return r; }
int g(int *p) { int r = f(p, 1); return r; }
