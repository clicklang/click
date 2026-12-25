struct rc { char c; int x; };
void ca(struct rc *d, int n);
void g(unsigned char *q, int n);
void f(struct rc *d, int n) { ca(d, n); g((unsigned char *)(void *)d, 8 * n); }
