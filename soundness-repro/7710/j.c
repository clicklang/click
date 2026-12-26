struct s { int k; int *d; struct s *next; int *e; unsigned long w; };
void sw(void); void op(int *p); void one(void); void vw(void);
int n(void) { return 0; }
int c1(int c) { if (c) { op(0); } else { op(0); } return 0; }
int c2(int c, int *p) { if (c) { *p = 1; } else { *p = 2; } return 0; }
int k1(void) { sw(); return 0; }
int k2(void) { one(); return 0; }
int k3(void) { vw(); return 0; }
int l1(int *p, int n) { while (n > 0) { *p = n; n = n - 1; } return 0; }
int l2(int n) { while (n > 0) { sw(); n = n - 1; } return 0; }
int st(int *p) { *p = 3; return 0; }
int *r1(int *r) { int *s = r + 1; return s; }
int t0(int *x, int *y) { return 0; }
int t1(int *x, int *y) { sw(); return 0; }
int t2(int *x, int *y) { vw(); return 0; }
int t3(int *x, int *y) { one(); return 0; }
int t4(int *x, int *y, int c) { if (c) { one(); } else { vw(); } return 0; }
int t5(int *x, int *y, int c) { if (c) { vw(); } else { vw(); } return 0; }
typedef void (*cbt)(int *);
int w1(int *x, void (*cb)(int *)) { cb(x); return x == 0; }
int t6(int *x, int *y, int c) { if (c) { vw(); } else { op(0); } return 0; }
