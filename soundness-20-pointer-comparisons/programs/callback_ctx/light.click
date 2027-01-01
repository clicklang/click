verifying "t.c";
int32 f(struct ctx* c, int32* me) { owns *c; views *me; ensures result == 0 or result == 1; requires c->cur == me or address(c->cur) != address(me); }
