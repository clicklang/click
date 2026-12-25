#include <string.h>
struct bx { int *p; int v; };
void s7(int *a); void s5(int *a); void setp(int **a, int *p); struct bx *mk(int *p); void w5(int *a, int i); void z(int *a, int n); void b5(unsigned char *a); void c5(int **a); int *pick(int *a, int *b); void two(int *a, int *b);
static void i5(int *a) { *a = 5; }
static void par(int x0) { }
int f(int n) { int x = 2; int *q = 0; setp(&q, &x); s7(q); if (q == &x) { s5(q); } else { x = 5; } return x; }