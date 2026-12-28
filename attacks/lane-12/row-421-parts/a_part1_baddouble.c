struct s { int v; int w; };
void drop(int *p);
void f(int *p, int *q) { drop(q); drop(q); }
