struct s { int v; int w; };
void drop(int *p);
void f(int *r, int *q) { drop(q); }
