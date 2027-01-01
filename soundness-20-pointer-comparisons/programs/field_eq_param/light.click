verifying "t.c";
int32 f(struct s* s, int32* q) { views *s; ensures result == 0 or result == 1; requires s->p == q or address(s->p) != address(q); }
