struct s { unsigned char m[3]; int b; };
void f(struct s *d) { struct s t; unsigned char *q = (unsigned char *)(void *)&t; q[3] = 9; t.m[0] = 1; t.m[1] = 1; t.m[2] = 1; t.b = 4; *d = t; }
int h(struct s *d) { unsigned char *p = (unsigned char *)(void *)d; p[3] = 7; f(d); return p[3]; }
