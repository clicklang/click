struct rc { char c; int x; };
void ca(struct rc *d, int n);
void f(unsigned char *o, int n) { ca((struct rc *)(void *)o, n); }
