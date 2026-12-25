struct rc { int c; int x; };
void cr(struct rc *d);
void f(unsigned char *o, struct rc *d) { cr(d); }
