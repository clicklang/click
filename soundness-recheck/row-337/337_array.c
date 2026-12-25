struct q { int a; int b; };
int f(void) { struct q s; s.a = 7; s.b = 7; int b = 1; int a[3]; a[0] = 0; a[1] = 0; a[2] = 0; *(struct q *)(void *)&a[2] = s; return b; }
