#include <stdio.h>
static int *kept;
void take(int *d) { kept = d; }
int *getwr(void) { return kept; }          /* x is still written here */
void lose(int *d) { int u; *d = u; }       /* leaves *d unwritten */
void same(int *a, int *b) { if (a != b) __builtin_trap(); }
int f(void) { int x = 1; take(&x); int *q = getwr(); lose(q); same(q, &x); return x; }
int main(void) { printf("%d\n", f()); }
