struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void f(unsigned char *o, int c) { if (c) { g(o); } else { cp((struct rc *)(void *)o); } }
