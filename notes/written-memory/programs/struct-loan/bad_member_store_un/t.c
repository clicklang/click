struct rc { char c; int x; };
void cp(struct rc *d);
void g(unsigned char *q);
void cp2(struct rc *d);
void f(struct rc *d) { d->c = 1; d->x = 2; g((unsigned char *)(void *)d); }
