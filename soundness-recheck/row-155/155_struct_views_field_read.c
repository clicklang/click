struct s { char c; int i; };
int h(struct s *p) { unsigned char *q = (unsigned char *)(void *)p; return q[2] == q[2]; }
int f(void) { struct s v; v.c = 1; v.i = 2; return h(&v); }
