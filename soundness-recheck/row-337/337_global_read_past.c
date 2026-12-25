struct q { int a; int b; int c; int d; };
int g[2];
void f(struct q *p) { *p = *(struct q *)(void *)g; }
