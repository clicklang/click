#include <string.h>
#include <stdio.h>
void un(unsigned char *p); void lu(unsigned char *p); void fmt(unsigned char *p, int n); void lw(unsigned char *p); void lwn(unsigned char *p, int n);
void lby(unsigned char *p, int n); int rda(const unsigned char *p, int n);
int f(unsigned char *p, unsigned char *q, int n, int c) { un(p + 3); int i = 0; while (i < 3) { memset(p + 4, 0, 2); i = i + 1; } return p[0]; }
