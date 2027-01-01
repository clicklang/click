verifying "t.c";
int32 f(struct c* c, int32* k) { owns *c; views *k; ensures 0 == 0; requires c->key == k or address(c->key) != address(k); }
