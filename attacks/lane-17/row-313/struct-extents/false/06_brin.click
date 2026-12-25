verifying "06_brin.c";
resource vec(n: struct h*, d: int32*) { owns *n; owns d[0..n->len]; }
resource box(n: struct h*, d: int32*) { owns vec(n, d); }

void f(struct h* n, int32* d, int32* slot, int32* q, int32 c) {
 owns vec(n, d); consumes d[1..2]; owns *q;
 requires n->len == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot)); }
by { branch { true => { with (vec(n, d)) { step(); } have separate(vec(n, d), memory(*slot)) by close(); } false => { } } step(); step(); close(); }
