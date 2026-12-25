verifying "m_sib_F.c";
resource hd(a: struct h*) { owns a->len; }
resource vec(a: struct h*, d: int32*) { field t: int32; views a->len; owns d[0..a->len]; }
void f(struct h* a, int32* d, int32* slot) { owns v: vec(a, d); owns hd(a); requires a->len == 1; requires separate(v, memory(*slot)); } by { with(hd(a)) { step(); } have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }