verifying "t2_second_field.c";
resource vec(p: struct h*, d: int32*) { field tag: int32; owns *p; owns d[0..p->len]; }
void f(struct h* p, int32* d, int32* q) { owns v: vec(p, d); owns *q; requires separate(v, memory(d[5..6])); ensures separate(v, memory(d[5..6])); } by { step_until(function.exit); close(); }
