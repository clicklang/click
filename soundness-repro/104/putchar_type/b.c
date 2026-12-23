#include <stdio.h>
extern int hits; int f(void) { hits = 0; printf("a"); return hits; }
