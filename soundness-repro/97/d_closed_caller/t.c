struct S { int m[2][4]; int tail[8]; };
int rd(struct S *s) { return s->tail[1]; }
int f(struct S *s) { s->tail[1] = 1; return rd(s); }
int run(struct S *s) { s->tail[1] = 0; return f(s); }
