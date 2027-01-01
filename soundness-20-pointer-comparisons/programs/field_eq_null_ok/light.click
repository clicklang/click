verifying "t.c";
int32 f(struct s* s) { views *s; ensures result == 0 or result == 1; requires s->p == s->q or address(s->p) != address(s->q); }
