struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void mid(struct rc *d) { cp(d); }
void f(unsigned char *o) { mid((struct rc *)(void *)o); }
