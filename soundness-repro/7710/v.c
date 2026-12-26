#include <stdlib.h>
struct s { int k; int *d; struct s *next; int *e; unsigned long w; };
void ec(int *x); void es(struct s *h);
int h0(int *x) { ec(x); return *x; }
int h1(int *x) { int a = *x; ec(x); return a == *x; }
int h2(void) { int *p = malloc(4); if (p == 0) return 0; *p = 1; ec(p); return p == 0; }
int h3(int *x) { ec(x); *x = 5; return 0; }
int h4(int *x) { ec(x); free(x); return 0; }
int h5(int *x) { ec(x); ec(x); return 0; }
int *h6(int *x) { ec(x); return x; }
void h7(struct s *h, int *x) { ec(x); h->d = x; }
int h8(struct s *h, int *x) { h->d = x; ec(x); return h->d == 0; }
int h9(struct s *h) { es(h); return h->d == 0; }
int w1(int *x, void (*cb)(int*)) { cb(x); return x == 0; }
int j6(int *x, int n) { if (n > 0) { ec(x); } else { ec(x); } return 0; }
int bb(void) { int x; int *p = &x; x = 0; ec(p); return x; }
