struct q { int a; int b; int c; int d; };
int f(struct q *p) { int b = 1; int a = 1; *(struct q *)(void *)&a = *p; return b; }
