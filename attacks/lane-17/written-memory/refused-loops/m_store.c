#include <string.h>
#include <stdio.h>
void un(unsigned char *p); void lu(unsigned char *p); void fmt(unsigned char *p, int n); void lw(unsigned char *p); void lwn(unsigned char *p, int n);
int f(unsigned char *p, unsigned char *q, int n, int c) { int i = 0; while (i < 3) { p[i] = q[i]; p[i + 1] = q[i + 1]; i = i + 1; } return p[0]; }
