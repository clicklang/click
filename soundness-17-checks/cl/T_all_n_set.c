#include <string.h>
#include <stdio.h>
void un(unsigned char *p); void lu(unsigned char *p); void fmt(unsigned char *p, int n); void lw(unsigned char *p); void lwn(unsigned char *p, int n);
void lby(unsigned char *p, int n); int rda(const unsigned char *p, int n);
int rd(unsigned char *p); void eat(unsigned char *p);
int f(unsigned char *p, int n) { int u = 0;  int i = 0; while (i < n) { p[5] = 7; u = p[5]; i = i + 1; } return 0; }
