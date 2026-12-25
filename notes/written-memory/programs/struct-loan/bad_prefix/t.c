struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void g4(unsigned char *q);
void f(unsigned char *o) { cp((struct rc *)(void *)o); g4(o); }
