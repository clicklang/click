#include <stdio.h>
struct s { int *d; };
int f(struct s *, int *);
void attach(struct s *h, int *p) { h->d = p; }
void set7(struct s *h) { h->d[0] = 7; }
int main(void) { int a = 1, b = 2; struct s h = { &a }; printf("f returned %d\n", f(&h, &b)); }
