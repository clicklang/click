verifying "t.c";
int32 f(struct ctx* c, int32* me) { owns *c; views *me; views (c->cur)[0..1]; ensures result == 0 or result == 1; }
