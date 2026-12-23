#include <stdio.h>
int hits;
int putchar(int c) { hits = 1; return c; }
int f(void) { hits = 0; printf("a"); return hits; }
