struct box { int v; }; int abs(struct box b);
int f(void) { struct box b; b.v = -3; return abs(b); }
