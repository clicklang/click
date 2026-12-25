verifying "f_inst_refold_grow.c";
resource vec(p: struct h*, d: int32*) { field tag: int32; owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d, int32* q, int32* z) { consumes *p; consumes d[0..2]; requires p->len == 1; produces l: vec(p, d); ensures separate(l, memory(d[1..2])); } by { let l = fold(vec(p, d), { tag: 0 }); have separate(l, memory(d[1..2])) by { close(); } unfold(l); step(); let l = fold(vec(p, d), { tag: 0 });step_until(function.exit); close(); }
