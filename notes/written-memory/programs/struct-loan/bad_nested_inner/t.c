struct rc { char c; int x; };
struct ou { int h; struct rc r; };
void cp(struct rc *d);
void f(unsigned char *o) { cp(&((struct ou *)(void *)o)->r); }
