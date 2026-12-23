verifying "t.c";
int32 cq(struct t* s) { views s->p; ensures s->p != 0 implies result == 1; ensures s->p == 0 implies result == 0; }
int32 f() { ensures result == 1; }
