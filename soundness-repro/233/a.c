struct H { int *p; };
static void set(int *p, int v) { *p = v; }
int f(int n) { int i; int x = 1; struct H h; h.p = &x;
  for (i = 0; i < n; i++) { set(h.p, 7); } return x; }
