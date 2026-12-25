verifying "f_plain_refold_grow.c";
resource vec(p: struct h*, d: int32*) { owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d, int32* q, int32* z) { consumes *p; consumes d[0..2]; requires p->len == 1; produces vec(p, d); ensures separate(vec(p, d), memory(d[1..2])); } by { fold(vec(p, d)); have separate(vec(p, d), memory(d[1..2])) by { close(); } unfold(vec(p, d)); step(); fold(vec(p, d));step_until(function.exit); close(); }
