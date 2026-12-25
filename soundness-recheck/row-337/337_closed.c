struct q { int a; int b; int c; int d; };
int f(void) { struct q s; s.a = 7; s.b = 7; s.c = 7; s.d = 7; int b = 1; int a = 1; *(struct q *)(void *)&a = s; return b; }
