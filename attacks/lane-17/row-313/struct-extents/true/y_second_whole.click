verifying "y_second_whole.c";
resource vec(p: struct h*, d: int32*) { field tag: int32; owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d, int32* q, int32* z) { owns l: vec(p, d); owns *q; requires separate(l, memory(*z)); } by { step(); step(); have separate(l, memory(*z)) by { close(); } step_until(function.exit); close(); }
