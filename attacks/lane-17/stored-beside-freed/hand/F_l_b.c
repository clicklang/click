#include <stdlib.h>
int *make(void); int *remake(int *p); int *remakeb(int *p, int *b); void drop(int *p); void dropr(int *p); void drophalf(int *p); void dropb(int *p, int *b); void dropb7(int *p, int *b);
void dropin(int *p, int *b); void tidy(int **o, int *p); void redo(int **o, int *p); void scr(int **o, int *p); void dropcell(int **o); void moveout(int **o, int *p); void free2(int *p, int *q, int *b);
int f(int **a, int *b, int *c, int *p, int *q, int i) { int s = b[0]; int n = 0; while (n < 3) { int *m = make(); dropb(m, b); n = n + 1; } return b[0] == s; }
