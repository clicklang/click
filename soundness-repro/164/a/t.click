verifying "t.c";
int32 h(struct S *s) { requires s->t.a == 0; owns *s; ensures s->t == old(s->t); }
