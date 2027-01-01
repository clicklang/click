verifying "t.c";
int32 f(struct s* s) { views *s; ensures result == 0 or result == 1; requires s->d == &s->in[0] or address(s->d) != address(&s->in[0]); }
