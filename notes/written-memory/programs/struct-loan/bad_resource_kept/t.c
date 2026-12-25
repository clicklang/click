struct rc { char c; int x; };
void cr(struct rc *d);
void g(unsigned char *q);
void f(struct rc *d) { cr(d); g((unsigned char *)(void *)d); }
