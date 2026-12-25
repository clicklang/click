verifying "s4_views_whole.c";
resource vec(p: struct h*, d: int32*) { field tag: int32; views *p; owns d[0..p->len]; }
void bump(struct h* p) { owns p->len; ensures p->len == 2; } by { step_until(function.exit); close(); }
void f(struct h* p, int32* d) { owns v: vec(p, d); owns p->len; requires separate(v, memory(d[1..2])); ensures separate(v, memory(d[1..2])); } by { step_until(function.exit); close(); }
