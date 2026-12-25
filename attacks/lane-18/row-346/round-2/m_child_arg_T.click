verifying "m_child_arg_T.c";
resource part(k: int32, d: int32*) { owns d[0..k]; }
resource vec(a: struct h*, d: int32*) { field t: int32; views a->len; owns part(a->len, d); }
void f(struct h* a, int32* n, int32* d, int32* slot) { owns v: vec(a, d); owns a->len; requires a->len == 1; requires separate(v, memory(*slot)); } by { step();  step_until(function.exit); close(); }