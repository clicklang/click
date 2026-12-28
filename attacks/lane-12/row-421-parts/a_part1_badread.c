struct s { int v; int w; };
void drop(int *p);
int f(int *p, int *q) { drop(q); return *q; }
