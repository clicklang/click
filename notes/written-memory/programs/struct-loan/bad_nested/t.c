struct rc { char c; int x; };
struct ou { int h; struct rc r; };
void cn(struct ou *d);
void f(unsigned char *o) { cn((struct ou *)(void *)o); }
