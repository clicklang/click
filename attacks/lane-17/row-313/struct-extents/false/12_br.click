verifying "12_br.c";
resource vec(n: struct h*, d: int32*) { field tag: int32; owns *n; owns d[0..n->len]; }
void f(struct h* n, int32* d, int32* slot, int32* q, int32 c) { consumes v: vec(n, d); consumes d[1..2]; owns *q; requires n->len == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); produces *n; produces d[0..2]; }
by { unfold(v); step(); fold(v); if (c != 0) { step(); step(); have separate(v, memory(*slot)) by close(); unfold(v); step(); close(); } else { step(); step(); have separate(v, memory(*slot)) by close(); unfold(v); step(); close(); } }
