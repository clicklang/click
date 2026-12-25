struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void mid(unsigned char *o) { cp((struct rc *)(void *)o); }
void f(unsigned char *o) { mid(o); g(o); }
