verifying "t.c";
int32 f(struct s* s, int32* q) { views *s; views (s->p)[0..1]; views q[0..1]; ensures result == 0 or result == 1; }
