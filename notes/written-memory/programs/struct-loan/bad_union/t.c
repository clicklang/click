struct rc { char c; int x; };
union un { struct rc r; unsigned char b[8]; };
void cp(struct rc *d);
void g(unsigned char *q);
void f(union un *u) { cp(&u->r); g(u->b); }
