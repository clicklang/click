struct p { int c; int n; };
struct p rd(struct p *a) { return *a; }
int f(void) { struct p x; x = rd((struct p *)0); return 1; }
