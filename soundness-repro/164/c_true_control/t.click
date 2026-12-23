verifying "t.c";
int32 h(struct S *s) { owns *s; ensures s->t.a == old(s->t.a); ensures s->t.b == old(s->t.b); }
