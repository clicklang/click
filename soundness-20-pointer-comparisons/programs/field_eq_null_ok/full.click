verifying "t.c";
int32 f(struct s* s) { views *s; views (s->p)[0..1]; views (s->q)[0..1]; ensures result == 0 or result == 1; }
