struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void f(unsigned char *o, int n) { int j; cp((struct rc *)(void *)o); j = 0; while (j < 3) { g(o); j = j + 1; } }
