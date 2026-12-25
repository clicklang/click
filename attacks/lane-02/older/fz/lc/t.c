#include <stdio.h>
int f(int p) { int n = 0; for (int i = 0; i < 2; i++) { if (p > 1) { n = 7; break; } else { n = i; } n = n + 1; } n = n * 2; return n; }
int main(){for(int p=0;p<5;p++)printf("%d ",f(p));}